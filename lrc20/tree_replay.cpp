// Independent binary minimal-configuration tree replay.
//   K speeds, bad arc 1/(K+1), q prime, levels N_j = 2^j q, j = 0..J.
//   configuration at N: multiset of <= K residues mod N, none divisible by q, up to sign (stored folded 1..N/2, sorted).
//   bad(r,T): (K+1)*dist(T*r, N Z) < N.  WF: every T has a bad coordinate.  minimal: WF and every coordinate has a private time.
//   robustly dead (level j>=1): no K-vector containing Y is alive; alive = not all even and for every d=2^e | 2^j:
//        sum_{i: d !| w_i} g_i*ceil(2d/((K+1) g_i)) >= d  (g_i = gcd(w_i, d)).
//   tight (qt>0): K coordinates and for some e<=j with 2^e q >= qt the reduction mod 2^e q is a unit multiple of +-(1..K).
//   canon(c) = least sorted folded tuple u*c over the units u.  pi(Y) = canon(greedy deletion, last to first, on canon(Y mod N_j)).
//   TREE_0 = given roots (default: all minimal covers on <= smax classes); children of a non-tight X at level j < J:
//   canonical forms of the minimal WF Y at level j+1, not robustly dead, with pi(Y) = X.
// Search for the children: plain cover search over (one lift per coordinate of X) + (new residues); cuts:
//   mincut=1 : a decided element with no possible private time (sound: bad sets of the family only grow);
//   dp=1     : no completion of the known valuations can be alive (then every emitted Y below is robustly dead);
//   ker=1    : for j>=1 one odd coordinate of X keeps its lift x (the unit 1+N swaps the lifts of odd coordinates);
//   forced move / "must cover Z0" when the slots are exhausted.   All of them can be switched off (mincut=0 dp=0 ker=0).
// Every emitted Y is minimal WF by direct evaluation of the bad sets at ALL times of Z/N_{j+1}.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <unordered_map>
using namespace std;
typedef unsigned long long ull; typedef uint16_t u16;
static const int MAXK = 19, WMAX = 64, MAXL = 10;
static int K, q, J = 0, QT = 0, KER = 1, DP = 1, MINCUT = 1, PIALL = 0, THREADS = 1, SMAX = 99, SPLIT = 0, DUMPLEV = 99, NOPI = 0, SH_I = 0, SH_N = 1; static ull DUMPMOD = 0;
static string MODE = "dfs", INF, OUTF, OPENF, DUMPF;
struct Cfg { uint8_t n; u16 v[MAXK]; };
static inline bool operator<(const Cfg& a, const Cfg& b) { if (a.n != b.n) return a.n < b.n; for (int i = 0; i < a.n; i++) if (a.v[i] != b.v[i]) return a.v[i] < b.v[i]; return false; }
static inline bool operator==(const Cfg& a, const Cfg& b) { if (a.n != b.n) return false; for (int i = 0; i < a.n; i++) if (a.v[i] != b.v[i]) return false; return true; }
static int gcdi(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static long long invmod(long long a, long long m) { if (m == 1) return 0; long long r0 = m, r1 = a % m, s0 = 0, s1 = 1; while (r1) { long long t = r0 / r1; long long r2 = r0 - t * r1; r0 = r1; r1 = r2; long long s2 = s0 - t * s1; s0 = s1; s1 = s2; } if (r0 != 1) { fprintf(stderr, "invmod: not a unit\n"); exit(3); } return ((s0 % m) + m) % m; }
struct Lev { int j, N, H, W, m; vector<ull> bad; vector<u16> inv0; vector<uint8_t> val; vector<vector<u16>> cov; ull full[WMAX];
  const ull* b(int r) const { return &bad[(size_t)r * W]; } };
static Lev LV[MAXL + 2];
static void build(int j) {
  Lev& l = LV[j]; l.j = j; l.N = q << j; l.m = 1 << j; l.H = l.N / 2; l.W = (l.H + 63) / 64; int N = l.N, H = l.H, W = l.W;
  if (W > WMAX) { fprintf(stderr, "modulus too large\n"); exit(2); }
  l.bad.assign((size_t)(H + 1) * W, 0); l.cov.assign(H + 1, {}); l.inv0.assign(H + 1, 0); l.val.assign(H + 1, 0);
  memset(l.full, 0, sizeof l.full); for (int T = 1; T <= H; T++) l.full[(T - 1) >> 6] |= 1ULL << ((T - 1) & 63);
  for (int r = 1; r <= H; r++) { if (r % q == 0) continue;
    for (int T = 1; T <= H; T++) { long long x = (long long)T * r % N; long long d = x < N - x ? x : N - x;
      if ((long long)(K + 1) * d < N) { l.bad[(size_t)r * W + ((T - 1) >> 6)] |= 1ULL << ((T - 1) & 63); l.cov[T].push_back((u16)r); } }
    int v = 0; while (v < j && ((r >> v) & 1) == 0) v++; l.val[r] = (uint8_t)v; int g = 1 << v; l.inv0[r] = (u16)invmod(r / g, N / g); }
}
static inline int foldN(long long x, int N) { x %= N; if (x < 0) x += N; return (int)(x < N - x ? x : N - x); }
static void sortc(u16* t, int n) { for (int a = 1; a < n; a++) { u16 x = t[a]; int b = a; while (b > 0 && t[b - 1] > x) { t[b] = t[b - 1]; b--; } t[b] = x; } }
// canonical form: least sorted folded tuple over all units.  The least possible first entry is g = min gcd(c_i, m), reached
// exactly by the units u with u*c_i = +-g for a coordinate of gcd g; only these are tried (selftest compares with all units).
static void canon(const Cfg& c, const Lev& l, Cfg& out) {
  int N = l.N, n = c.n; int vm = 99; for (int i = 0; i < n; i++) vm = min(vm, (int)l.val[c.v[i]]);
  int g = 1 << vm, M = N / g; bool have = false; u16 t[MAXK]; out.n = (uint8_t)n;
  for (int i = 0; i < n; i++) if (l.val[c.v[i]] == vm) { int u0 = l.inv0[c.v[i]];
    for (int k = 0; k < g; k++) { int u = u0 + k * M; if (u % q == 0 || (l.j > 0 && (u & 1) == 0)) continue;
      for (int a = 0; a < n; a++) t[a] = (u16)foldN((long long)u * c.v[a], N);
      sortc(t, n);
      if (!have || lexicographical_compare(t, t + n, out.v, out.v + n)) { memcpy(out.v, t, n * sizeof(u16)); have = true; } } }
  if (!have) { fprintf(stderr, "canon: no candidate\n"); exit(3); }
}
static void canon_brute(const Cfg& c, const Lev& l, Cfg& out) { int N = l.N, n = c.n; bool have = false; u16 t[MAXK]; out.n = (uint8_t)n;
  for (int u = 1; u < N; u++) if (gcdi(u, N) == 1) { for (int a = 0; a < n; a++) t[a] = (u16)foldN((long long)u * c.v[a], N); sortc(t, n);
    if (!have || lexicographical_compare(t, t + n, out.v, out.v + n)) { memcpy(out.v, t, n * sizeof(u16)); have = true; } } }
// definition-level test at all times
static bool wf_min(const Cfg& c, const Lev& l, bool& wf) { int W = l.W; ull any[WMAX], tw[WMAX]; memset(any, 0, W * 8); memset(tw, 0, W * 8);
  for (int i = 0; i < c.n; i++) { const ull* k = l.b(c.v[i]); for (int w = 0; w < W; w++) { tw[w] |= any[w] & k[w]; any[w] |= k[w]; } }
  wf = true; for (int w = 0; w < W; w++) if (any[w] != l.full[w]) wf = false;
  for (int i = 0; i < c.n; i++) { const ull* k = l.b(c.v[i]); bool p = false; for (int w = 0; w < W; w++) if (k[w] & ~tw[w]) { p = true; break; } if (!p) return false; }
  return true; }
// alive profile at level L (cnt[v] = number of coordinates of valuation v, v = 0..L, sum = K)
static bool alive(const int* cnt, int L) { if (L == 0) return true; if (cnt[0] == 0) return false;
  for (int e = 1; e <= L; e++) { long long d = 1LL << e, s = 0; int E = 0; for (int v = 0; v < e; v++) if (cnt[v]) { E += cnt[v]; s += (long long)cnt[v] * (1LL << v) * (((1LL << (e - v + 1)) + K) / (K + 1)); } if (E && s < d) return false; }
  return true; }
static bool pad_alive(int* cnt, int L, int v0, int left) { if (left == 0) return alive(cnt, L);
  for (int v = v0; v <= L; v++) { cnt[v]++; bool a = pad_alive(cnt, L, v, left - 1); cnt[v]--; if (a) return true; } return false; }
// can a K-vector containing: cnt (known valuations), u coordinates of valuation L-1 or L, be alive at level L ?
static bool can_alive(int* cnt, int u, int L) {
  if (L == 0) return true;
  static thread_local unordered_map<ull, bool> memo; ull key = (ull)L; int n = u; for (int v = 0; v <= L; v++) { key = key * 32 + cnt[v]; n += cnt[v]; } key = key * 32 + u;
  auto it = memo.find(key); if (it != memo.end()) return it->second;
  bool r = false; for (int a = 0; a <= u && !r; a++) { cnt[L - 1] += a; cnt[L] += u - a; r = pad_alive(cnt, L, 0, K - n); cnt[L - 1] -= a; cnt[L] -= u - a; }
  memo[key] = r; return r; }
static bool robust_dead(const Cfg& c, const Lev& l) { if (l.j == 0) return false; int cnt[MAXL + 2]; memset(cnt, 0, sizeof cnt); for (int i = 0; i < c.n; i++) cnt[l.val[c.v[i]]]++; return !can_alive(cnt, 0, l.j); }
static bool is_tight(const Cfg& c, const Lev& l) { if (!QT || c.n != K) return false;
  for (int e = 0; e <= l.j; e++) { int M = q << e; if (M < QT) continue; int r[MAXK]; bool ok = true;
    for (int i = 0; i < K; i++) { r[i] = foldN(c.v[i], M); if (r[i] == 0) ok = false; } if (!ok) continue; sort(r, r + K);
    for (int a = 0; a < K; a++) { if (gcdi(r[a], M) != 1) continue; int s[MAXK]; for (int i = 1; i <= K; i++) s[i - 1] = foldN((long long)r[a] * i, M); sort(s, s + K);
      bool eq = true; for (int i = 0; i < K; i++) if (s[i] != r[i]) { eq = false; break; } if (eq) return true; } }
  return false; }
static void canonical_parent(const Cfg& Y, const Lev& P, Cfg& out) {
  Cfg R, Rc; R.n = Y.n; for (int i = 0; i < Y.n; i++) R.v[i] = (u16)foldN(Y.v[i], P.N); canon(R, P, Rc); int n = Rc.n, W = P.W; bool keep[MAXK]; for (int i = 0; i < n; i++) keep[i] = true;
  for (int i = n - 1; i >= 0; i--) { ull any[WMAX]; memset(any, 0, W * 8); for (int a = 0; a < n; a++) if (keep[a] && a != i) { const ull* k = P.b(Rc.v[a]); for (int w = 0; w < W; w++) any[w] |= k[w]; }
    bool f = true; for (int w = 0; w < W; w++) if (any[w] != P.full[w]) { f = false; break; } if (f) keep[i] = false; }
  Cfg S; S.n = 0; for (int i = 0; i < n; i++) if (keep[i]) S.v[S.n++] = Rc.v[i]; canon(S, P, out); }
struct Stat { ull search = 0, emit = 0, rd = 0, pirej = 0, kept = 0; };
struct Exp {
  const Lev* C; const Lev* P; const Cfg* X; int sig, nQ; u16 lf[MAXK][2]; int8_t dec[MAXK]; u16 Qr[MAXK]; vector<ull> forb; vector<u16> arena; vector<Cfg>* out; Stat st;
  void emit() {
    st.emit++; Cfg Y; Y.n = 0; for (int i = 0; i < sig; i++) Y.v[Y.n++] = lf[i][dec[i]]; for (int i = 0; i < nQ; i++) Y.v[Y.n++] = Qr[i];
    if (P) { if (robust_dead(Y, *C)) { st.rd++; return; }
      if (!NOPI && (nQ > 0 || PIALL)) { Cfg par; canonical_parent(Y, *P, par); if (!(par == *X)) { st.pirej++; return; } } }
    Cfg Yc; canon(Y, *C, Yc); out->push_back(Yc); st.kept++;
    if (out->size() >= (1u << 21)) { sort(out->begin(), out->end()); out->erase(unique(out->begin(), out->end()), out->end()); } }
  void rec() {
    st.search++; int W = C->W; int declist[MAXK], ndecl = 0; size_t amark = arena.size();
    for (;;) {
      ull cv[WMAX], tw[WMAX]; memset(cv, 0, W * 8); memset(tw, 0, W * 8); int und = -1, nund = 0;
      for (int i = 0; i < sig; i++) { const ull* a = C->b(lf[i][0]); const ull* b = C->b(lf[i][1]);
        if (dec[i] < 0) { if (und < 0) und = i; nund++; for (int w = 0; w < W; w++) { ull k = a[w] & b[w]; tw[w] |= cv[w] & k; cv[w] |= k; } }
        else { const ull* k = dec[i] ? b : a; for (int w = 0; w < W; w++) { tw[w] |= cv[w] & k[w]; cv[w] |= k[w]; } } }
      for (int i = 0; i < nQ; i++) { const ull* k = C->b(Qr[i]); for (int w = 0; w < W; w++) { tw[w] |= cv[w] & k[w]; cv[w] |= k[w]; } }
      bool uncovered = false; ull U[WMAX]; for (int w = 0; w < W; w++) { U[w] = C->full[w] & ~cv[w]; if (U[w]) uncovered = true; }
      if (MINCUT || (!uncovered && nund == 0)) { bool cut = false;
        for (int i = 0; i < sig && !cut; i++) if (dec[i] >= 0) { const ull* k = C->b(lf[i][dec[i]]); bool p = false; for (int w = 0; w < W; w++) if (k[w] & ~tw[w]) { p = true; break; } if (!p) cut = true; }
        for (int i = 0; i < nQ && !cut; i++) { const ull* k = C->b(Qr[i]); bool p = false; for (int w = 0; w < W; w++) if (k[w] & ~tw[w]) { p = true; break; } if (!p) cut = true; }
        if (cut) break; }
      if (DP && P) { int L = C->j; int cnt[MAXL + 2]; memset(cnt, 0, sizeof cnt); int u = 0;
        for (int i = 0; i < sig; i++) { if (dec[i] >= 0) cnt[C->val[lf[i][dec[i]]]]++; else { int v0 = C->val[lf[i][0]], v1 = C->val[lf[i][1]]; if (v0 == v1) cnt[v0]++; else { if (min(v0, v1) != L - 1 || max(v0, v1) != L) { fprintf(stderr, "INTERNAL: lift valuations\n"); exit(3); } u++; } } }
        for (int i = 0; i < nQ; i++) cnt[C->val[Qr[i]]]++;
        if (!can_alive(cnt, u, L)) break; }
      if (!uncovered) { if (nund == 0) { emit(); break; } dec[und] = 0; rec(); dec[und] = 1; rec(); dec[und] = -1; break; }
      ull o1[WMAX], o2[WMAX], o3[WMAX]; memset(o1, 0, W * 8); memset(o2, 0, W * 8); memset(o3, 0, W * 8);
      for (int i = 0; i < sig; i++) if (dec[i] < 0) { const ull* a = C->b(lf[i][0]); const ull* b = C->b(lf[i][1]); for (int w = 0; w < W; w++) { ull e = a[w] | b[w]; o3[w] |= o2[w] & e; o2[w] |= o1[w] & e; o1[w] |= e; } }
      int fr = K - sig - nQ; int t = -1; bool z0 = false; ull Z0[WMAX];
      for (int w = 0; w < W; w++) { Z0[w] = U[w] & ~o1[w]; if (Z0[w] && t < 0) { t = w * 64 + __builtin_ctzll(Z0[w]); z0 = true; } }
      if (z0 && fr == 0) break;
      if (!z0) { int t1 = -1, t2 = -1, t3 = -1;
        for (int w = 0; w < W; w++) { ull a = U[w] & o1[w] & ~o2[w]; if (a && t1 < 0) t1 = w * 64 + __builtin_ctzll(a); ull b = U[w] & o2[w] & ~o3[w]; if (b && t2 < 0) t2 = w * 64 + __builtin_ctzll(b); if (U[w] && t3 < 0) t3 = w * 64 + __builtin_ctzll(U[w]); }
        if (fr == 0 && t1 >= 0) { // forced move: the only element that can be bad at t1 is one lift of one coordinate
          int w = t1 >> 6; ull bit = 1ULL << (t1 & 63); int fi = -1, fl = -1;
          for (int i = 0; i < sig; i++) if (dec[i] < 0) { if (C->b(lf[i][0])[w] & bit) { fi = i; fl = 0; } else if (C->b(lf[i][1])[w] & bit) { fi = i; fl = 1; } }
          dec[fi] = (int8_t)fl; declist[ndecl++] = fi; continue; }
        t = t1 >= 0 ? t1 : (t2 >= 0 ? t2 : t3); }
      { int w = t >> 6; ull bit = 1ULL << (t & 63);
        for (int i = 0; i < sig; i++) if (dec[i] < 0) { int l = -1; if (C->b(lf[i][0])[w] & bit) l = 0; else if (C->b(lf[i][1])[w] & bit) l = 1; if (l < 0) continue;
          dec[i] = (int8_t)l; rec(); dec[i] = (int8_t)(1 - l); declist[ndecl++] = i; }
        if (fr > 0) { const vector<u16>& cl = C->cov[t + 1];
          for (u16 r : cl) { if (forb[r >> 6] & (1ULL << (r & 63))) continue;
            if (z0 && fr == 1) { const ull* k = C->b(r); bool ok = true; for (int w2 = 0; w2 < W; w2++) if (Z0[w2] & ~k[w2]) { ok = false; break; } if (!ok) continue; }
            Qr[nQ++] = r; rec(); nQ--; forb[r >> 6] |= 1ULL << (r & 63); arena.push_back(r); } } }
      break; }
    for (int i = 0; i < ndecl; i++) dec[declist[i]] = -1;
    while (arena.size() > amark) { u16 r = arena.back(); arena.pop_back(); forb[r >> 6] &= ~(1ULL << (r & 63)); }
  }
  // children of X (level j) at level j+1; X = null: minimal covers at level 0 containing class 1
  void run(const Cfg* X_, int j, vector<Cfg>& res) {
    out = &res; res.clear(); X = X_; nQ = 0;
    if (!X) { C = &LV[0]; P = nullptr; sig = 0; Qr[nQ++] = 1; }
    else { C = &LV[j + 1]; P = &LV[j]; sig = X->n; int N = P->N; bool fixed = false;
      for (int i = 0; i < sig; i++) { lf[i][0] = X->v[i]; lf[i][1] = (u16)(N - X->v[i]); dec[i] = -1; if (KER && j >= 1 && !fixed && (X->v[i] & 1)) { dec[i] = 0; fixed = true; } } }
    forb.assign((C->H >> 6) + 2, 0); arena.clear(); rec();
    sort(res.begin(), res.end()); res.erase(unique(res.begin(), res.end()), res.end()); }
};
struct Th { Exp ex[MAXL + 1]; ull nodes[MAXL + 2] = {0}, tight[MAXL + 2] = {0}, bysize[MAXL + 2][MAXK + 1] = {{0}}, open = 0, maxch = 0; Stat st[MAXL + 2]; vector<Cfg> openl; string dump; };
static mutex MU; static FILE* DF = nullptr;
static inline ull hsh(const Cfg& c) { ull h = 1469598103934665603ULL ^ c.n; for (int i = 0; i < c.n; i++) { h ^= c.v[i]; h *= 1099511628211ULL; } h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32; return h; }
static string cstr(const Cfg& c) { string s; char b[16]; for (int i = 0; i < c.n; i++) { snprintf(b, sizeof b, i ? " %d" : "%d", c.v[i]); s += b; } return s; }
static void dfs(Th& th, const Cfg& X, int j) {
  th.nodes[j]++; th.bysize[j][X.n]++;
  if (DF && (j >= DUMPLEV || (DUMPMOD && hsh(X) % DUMPMOD == 0))) { th.dump += to_string(j) + " : " + cstr(X) + "\n"; if (th.dump.size() > (1 << 16)) { lock_guard<mutex> g(MU); fputs(th.dump.c_str(), DF); th.dump.clear(); } }
  if (is_tight(X, LV[j])) { th.tight[j]++; return; }
  if (j == J) { th.open++; if (th.openl.size() < 5000000) th.openl.push_back(X); return; }
  vector<Cfg> ch; Exp& e = th.ex[j]; e.st = Stat(); e.run(&X, j, ch);
  th.st[j].search += e.st.search; th.st[j].emit += e.st.emit; th.st[j].rd += e.st.rd; th.st[j].pirej += e.st.pirej; th.st[j].kept += e.st.kept; th.maxch = max<ull>(th.maxch, ch.size());
  for (auto& y : ch) dfs(th, y, j + 1);
}
static bool read_cfgs(const string& fn, vector<Cfg>& v) { FILE* f = fopen(fn.c_str(), "r"); if (!f) return false; char line[4096];
  while (fgets(line, sizeof line, f)) { Cfg c; c.n = 0; char* p = line; for (;;) { char* e; long x = strtol(p, &e, 10); if (e == p) break; p = e; if (c.n >= K) { fprintf(stderr, "bad line\n"); exit(3); } c.v[c.n++] = (u16)x; } if (c.n) v.push_back(c); }
  fclose(f); return true; }
int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: rep K q J=.. qt=.. mode=root|dfs|selftest [in= out= open= smax= split=0|1 shard=i/n threads= ker= dp= mincut= piall= nopi= dump= dumpmod= dumplev=]\n"); return 2; }
  K = atoi(argv[1]); q = atoi(argv[2]);
  for (int i = 3; i < argc; i++) { string a = argv[i]; size_t e = a.find('='); string k = a.substr(0, e), v = a.substr(e + 1);
    if (k == "J") J = atoi(v.c_str()); else if (k == "qt") QT = atoi(v.c_str()); else if (k == "mode") MODE = v; else if (k == "in") INF = v; else if (k == "out") OUTF = v; else if (k == "open") OPENF = v;
    else if (k == "smax") SMAX = atoi(v.c_str()); else if (k == "split") SPLIT = atoi(v.c_str()); else if (k == "threads") THREADS = atoi(v.c_str()); else if (k == "ker") KER = atoi(v.c_str()); else if (k == "dp") DP = atoi(v.c_str());
    else if (k == "mincut") MINCUT = atoi(v.c_str()); else if (k == "piall") PIALL = atoi(v.c_str()); else if (k == "nopi") NOPI = atoi(v.c_str()); else if (k == "dump") DUMPF = v; else if (k == "dumpmod") DUMPMOD = strtoull(v.c_str(), 0, 10); else if (k == "dumplev") DUMPLEV = atoi(v.c_str()); else if (k == "shard") { sscanf(v.c_str(), "%d/%d", &SH_I, &SH_N); }
    else { fprintf(stderr, "unknown option %s\n", k.c_str()); return 2; } }
  if ((K > 17 && !(K == 18 && q == 37 && J == 6)) || J > MAXL) { fprintf(stderr, "K or J too large\n"); return 2; }
  for (int j = 0; j <= J; j++) build(j);
  if (MODE == "selftest") { ull s = 12345; auto rnd = [&]() { s = s * 6364136223846793005ULL + 1442695040888963407ULL; return (unsigned)(s >> 33); }; long bad = 0, tot = 0;
    for (int j = 0; j <= J; j++) for (int it = 0; it < 3000; it++) { Cfg c; c.n = 1 + rnd() % K; int sh = rnd() % (j + 1); for (int i = 0; i < c.n; i++) { int r; do { r = 1 + rnd() % LV[j].H; if (rnd() % 2) r = (r >> sh) << sh; } while (r == 0 || r % q == 0); c.v[i] = (u16)r; }
        Cfg a, b; canon(c, LV[j], a); canon_brute(c, LV[j], b); tot++; if (!(a == b)) bad++; }
    printf("selftest canon vs all units: %ld cases, %ld mismatches\n", tot, bad); return bad ? 1 : 0; }
  // level 0
  vector<Cfg> roots;
  if (!INF.empty()) { vector<Cfg> in; if (!read_cfgs(INF, in)) { fprintf(stderr, "cannot read %s\n", INF.c_str()); return 3; }
    for (auto& c : in) { sortc(c.v, c.n); bool wf; bool mn = wf_min(c, LV[0], wf); if (!wf || !mn) { fprintf(stderr, "input line is not a minimal cover\n"); return 3; } Cfg cc; canon(c, LV[0], cc); roots.push_back(cc); }
    sort(roots.begin(), roots.end()); roots.erase(unique(roots.begin(), roots.end()), roots.end()); }
  else { Exp e; vector<Cfg> all; e.run(nullptr, -1, all); for (auto& c : all) { bool wf; bool mn = wf_min(c, LV[0], wf); if (!wf || !mn) { fprintf(stderr, "INTERNAL root\n"); return 3; } if (c.n <= SMAX) roots.push_back(c); }
    fprintf(stderr, "level 0: %zu orbits of minimal covers on <= %d classes (search nodes %llu, emitted %llu)\n", roots.size(), min(SMAX, K), e.st.search, e.st.emit); }
  if (MODE == "root") { FILE* f = fopen(OUTF.c_str(), "w"); for (auto& c : roots) fprintf(f, "%s\n", cstr(c).c_str()); fclose(f); int bs[MAXK + 1] = {0}; for (auto& c : roots) bs[c.n]++; printf("K=%d q=%d roots=%zu by size:", K, q, roots.size()); for (int s = 0; s <= K; s++) if (bs[s]) printf(" %d:%d", s, bs[s]); printf("\n"); return 0; }
  if (!DUMPF.empty()) DF = fopen(DUMPF.c_str(), "w");
  vector<Th> th(THREADS); vector<Cfg> tasks; int tlev = 0;
  if (SPLIT && J >= 1) { Th& t0 = th[0]; for (auto& X : roots) { t0.nodes[0]++; t0.bysize[0][X.n]++; if (is_tight(X, LV[0])) { t0.tight[0]++; continue; } vector<Cfg> ch; Exp& e = t0.ex[0]; e.st = Stat(); e.run(&X, 0, ch);
      t0.st[0].search += e.st.search; t0.st[0].emit += e.st.emit; t0.st[0].rd += e.st.rd; t0.st[0].pirej += e.st.pirej; t0.st[0].kept += e.st.kept; t0.maxch = max<ull>(t0.maxch, ch.size()); for (auto& y : ch) tasks.push_back(y); }
    tlev = 1; }
  else tasks = roots;
  if (SH_N > 1) { vector<Cfg> t2; for (size_t i = 0; i < tasks.size(); i++) if ((int)(i % SH_N) == SH_I) t2.push_back(tasks[i]); fprintf(stderr, "shard %d/%d: %zu of %zu tasks at level %d (tasks are sorted; shards partition them by index)\n", SH_I, SH_N, t2.size(), tasks.size(), tlev); tasks.swap(t2); }
  atomic<size_t> next(0); vector<thread> pool;
  for (int a = 0; a < THREADS; a++) pool.emplace_back([&, a]() { for (;;) { size_t i = next.fetch_add(1); if (i >= tasks.size()) break; dfs(th[a], tasks[i], tlev); } });
  for (auto& t : pool) t.join();
  ull open = 0, maxch = 0; vector<Cfg> openl; if (DF) { for (auto& t : th) fputs(t.dump.c_str(), DF); fclose(DF); }
  printf("rep K=%d q=%d J=%d qt=%d roots=%zu ker=%d dp=%d mincut=%d piall=%d nopi=%d\n", K, q, J, QT, roots.size(), KER, DP, MINCUT, PIALL, NOPI);
  for (int j = 0; j <= J; j++) { ull n = 0, tg = 0; Stat s; ull bs[MAXK + 1] = {0}; for (auto& t : th) { n += t.nodes[j]; tg += t.tight[j]; s.search += t.st[j].search; s.emit += t.st[j].emit; s.rd += t.st[j].rd; s.pirej += t.st[j].pirej; s.kept += t.st[j].kept; for (int k = 0; k <= K; k++) bs[k] += t.bysize[j][k]; }
    printf("L%d N=%d nodes=%llu tight=%llu | expansion: search=%llu minimalWF_emitted=%llu robustly_dead=%llu other_parent=%llu kept_with_repeats=%llu | by size:", j, LV[j].N, n, tg, s.search, s.emit, s.rd, s.pirej, s.kept); for (int k = 0; k <= K; k++) if (bs[k]) printf(" %d:%llu", k, bs[k]); printf("\n"); }
  for (auto& t : th) { open += t.open; maxch = max(maxch, t.maxch); for (auto& c : t.openl) openl.push_back(c); }
  printf("open=%llu max_children=%llu RESULT %s\n", open, maxch, open ? "OPEN" : "CLOSED");
  if (!OPENF.empty()) { sort(openl.begin(), openl.end()); FILE* f = fopen(OPENF.c_str(), "w"); for (auto& c : openl) fprintf(f, "%s\n", cstr(c).c_str()); fclose(f); }
  return 0;
}
