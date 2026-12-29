import Sound
namespace Gale
set_option maxHeartbeats 30000000
set_option maxRecDepth 25000
set_option linter.style.longLine false

def b_1_1_0 : Board := ⟨1,12,4,0x6415c1640601,0⟩
private def words_1_1_0 : ℕ := 0x100000000000000090000000000000007000000000000000c0000000000000005
private theorem pref_1_1_0_5 : Prefix b_1_1_0 words_1_1_0 5 :=
  extend (start b_1_1_0 words_1_1_0) [
  0xc10805ec8200,
  0x309,
  0x4000000c204060c4204,
  0x810c062c8300,
  0x4018020c204060c4000] (by decide +kernel)
theorem r_1_1_0 : Rejects b_1_1_0 := finish (k := 4) pref_1_1_0_5 (by decide +kernel)

end Gale
