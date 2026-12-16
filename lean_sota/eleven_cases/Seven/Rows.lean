import Seven.Models

/-! Explicit rational checks of the seven rows in SEVEN.md. -/
namespace Eleven.Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem row_1_2 :
    (Pinned 1 2 (9/5) (15/8) ∧ NextGap 1 2 8 (15/8) (17/8) (15/7)) ∧
    Listed 1 2 (9/5) (15/8) [9, 13] := by
  have pin : Pinned 1 2 (9/5) (15/8) := by
    refine ⟨?_,⟨5,?_,1,?_⟩,⟨8,?_,-2,?_⟩,
      72,75,40,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨0,?_,?_⟩, ⟨0,?_,?_⟩, ⟨1,?_,?_⟩, ⟨1,?_,?_⟩, ⟨1,?_,?_⟩, ⟨1,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 1 2 8 (15/8) (17/8) (15/7) := by
    refine ⟨?_,⟨1,?_⟩,?_,⟨?_, ⟨0,?_,?_⟩, ⟨0,?_,?_⟩, ⟨1,?_,?_⟩, ⟨1,?_,?_⟩, ⟨1,?_,?_⟩, ⟨2,?_,?_⟩⟩,⟨7,?_,-2,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap⟩,?_⟩
  intro w
  rw [listed_criterion w 1 2 72 75 40 (by decide) (9/5) (15/8) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 ∨ w=19 ∨ w=20 ∨ w=21 ∨ w=22 ∨ w=23 ∨ w=24 ∨ w=25 ∨ w=26 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro (rfl|rfl)
    · exact ⟨by decide,2,by decide,by decide⟩
    · exact ⟨by decide,3,by decide,by decide⟩

theorem row_4_7 :
    Model 4 7 (113/22) (135/26) (137/26) (53/10) (813/154) ∧
    Listed 4 7 (113/22) (135/26) [31] := by
  have pin : Pinned 4 7 (113/22) (135/26) := by
    refine ⟨?_,⟨22,?_,14,?_⟩,⟨26,?_,-17,?_⟩,
      1469,1485,286,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨2,?_,?_⟩, ⟨4,?_,?_⟩, ⟨12,?_,?_⟩, ⟨14,?_,?_⟩, ⟨16,?_,?_⟩, ⟨19,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 4 7 26 (135/26) (137/26) (53/10) := by
    refine ⟨?_,⟨16,?_⟩,?_,⟨?_, ⟨2,?_,?_⟩, ⟨4,?_,?_⟩, ⟨12,?_,?_⟩, ⟨14,?_,?_⟩, ⟨17,?_,?_⟩, ⟨19,?_,?_⟩⟩,⟨30,?_,-20,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 4 7 1469 1485 286 (by decide) (113/22) (135/26) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=31 ∨ w=32 ∨ w=33 ∨ w=34 ∨ w=35 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,20,by decide,by decide⟩

theorem row_6_31 :
    Model 6 31 (361/49) (591/80) (593/80) (639/86) (15628/2107) ∧
    Listed 6 31 (361/49) (591/80) [90] := by
  have pin : Pinned 6 31 (361/49) (591/80) := by
    refine ⟨?_,⟨49,?_,45,?_⟩,⟨80,?_,-74,?_⟩,
      28880,28959,3920,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨5,?_,?_⟩, ⟨28,?_,?_⟩, ⟨45,?_,?_⟩, ⟨68,?_,?_⟩, ⟨73,?_,?_⟩, ⟨79,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 6 31 80 (591/80) (593/80) (639/86) := by
    refine ⟨?_,⟨73,?_⟩,?_,⟨?_, ⟨5,?_,?_⟩, ⟨28,?_,?_⟩, ⟨45,?_,?_⟩, ⟨68,?_,?_⟩, ⟨74,?_,?_⟩, ⟨79,?_,?_⟩⟩,⟨86,?_,-80,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 6 31 28880 28959 3920 (by decide) (361/49) (591/80) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=87 ∨ w=88 ∨ w=89 ∨ w=90 ∨ w=91 ∨ w=92 ∨ w=93 ∨ w=94 ∨ w=95 ∨ w=96 ∨ w=97 ∨ w=98 ∨ w=99 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,83,by decide,by decide⟩

theorem row_7_10 :
    Model 7 10 (177/34) (215/41) (217/41) (85/16) (5041/952) ∧
    Listed 7 10 (177/34) (215/41) [49] := by
  have pin : Pinned 7 10 (177/34) (215/41) := by
    refine ⟨?_,⟨34,?_,22,?_⟩,⟨41,?_,-27,?_⟩,
      7257,7310,1394,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨4,?_,?_⟩, ⟨6,?_,?_⟩, ⟨20,?_,?_⟩, ⟨22,?_,?_⟩, ⟨26,?_,?_⟩, ⟨31,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 7 10 41 (215/41) (217/41) (85/16) := by
    refine ⟨?_,⟨26,?_⟩,?_,⟨?_, ⟨4,?_,?_⟩, ⟨6,?_,?_⟩, ⟨20,?_,?_⟩, ⟨22,?_,?_⟩, ⟨27,?_,?_⟩, ⟨31,?_,?_⟩⟩,⟨48,?_,-32,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 7 10 7257 7310 1394 (by decide) (177/34) (215/41) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=49 ∨ w=50 ∨ w=51 ∨ w=52 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,32,by decide,by decide⟩

theorem row_7_25 :
    Model 7 25 (113/64) (127/71) (129/71) (11/6) (10603/5824) ∧
    Listed 7 25 (113/64) (127/71) [81] := by
  have pin : Pinned 7 25 (113/64) (127/71) := by
    refine ⟨?_,⟨64,?_,14,?_⟩,⟨71,?_,-16,?_⟩,
      8023,8128,4544,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨1,?_,?_⟩, ⟨5,?_,?_⟩, ⟨10,?_,?_⟩, ⟨14,?_,?_⟩, ⟨15,?_,?_⟩, ⟨17,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 7 25 71 (127/71) (129/71) (11/6) := by
    refine ⟨?_,⟨15,?_⟩,?_,⟨?_, ⟨1,?_,?_⟩, ⟨5,?_,?_⟩, ⟨10,?_,?_⟩, ⟨14,?_,?_⟩, ⟨16,?_,?_⟩, ⟨17,?_,?_⟩⟩,⟨78,?_,-18,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 7 25 8023 8128 4544 (by decide) (113/64) (127/71) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=79 ∨ w=80 ∨ w=81 ∨ w=82 ∨ w=83 ∨ w=84 ∨ w=85 ∨ w=86 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,18,by decide,by decide⟩

theorem row_9_34 :
    Model 9 34 (137/61) (43/19) (217/95) (239/104) (50783/22204) ∧
    Listed 9 34 (137/61) (43/19) [110] := by
  have pin : Pinned 9 34 (137/61) (43/19) := by
    refine ⟨?_,⟨61,?_,17,?_⟩,⟨95,?_,-27,?_⟩,
      2603,2623,1159,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨2,?_,?_⟩, ⟨9,?_,?_⟩, ⟨17,?_,?_⟩, ⟨24,?_,?_⟩, ⟨26,?_,?_⟩, ⟨29,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 9 34 95 (43/19) (217/95) (239/104) := by
    refine ⟨?_,⟨26,?_⟩,?_,⟨?_, ⟨2,?_,?_⟩, ⟨9,?_,?_⟩, ⟨17,?_,?_⟩, ⟨24,?_,?_⟩, ⟨27,?_,?_⟩, ⟨29,?_,?_⟩⟩,⟨104,?_,-30,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 9 34 2603 2623 1159 (by decide) (137/61) (43/19) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=105 ∨ w=106 ∨ w=107 ∨ w=108 ∨ w=109 ∨ w=110 ∨ w=111 ∨ w=112 ∨ w=113 ∨ w=114 ∨ w=115 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,31,by decide,by decide⟩

theorem row_47_106 :
    Model 47 106 (1121/400) (991/353) (993/353) (695/247) (7877/2800) ∧
    Listed 47 106 (1121/400) (991/353) [405] := by
  have pin : Pinned 47 106 (1121/400) (991/353) := by
    refine ⟨?_,⟨400,?_,140,?_⟩,⟨353,?_,-124,?_⟩,
      395713,396400,141200,?_,?_,?_,?_,by decide +kernel⟩
    · refine ⟨?_, ⟨16,?_,?_⟩, ⟨37,?_,?_⟩, ⟨86,?_,?_⟩, ⟨107,?_,?_⟩, ⟨123,?_,?_⟩, ⟨140,?_,?_⟩⟩ <;> norm_num
    all_goals norm_num [Row]
  have gap : NextGap 47 106 353 (991/353) (993/353) (695/247) := by
    refine ⟨?_,⟨123,?_⟩,?_,⟨?_, ⟨16,?_,?_⟩, ⟨37,?_,?_⟩, ⟨86,?_,?_⟩, ⟨107,?_,?_⟩, ⟨124,?_,?_⟩, ⟨140,?_,?_⟩⟩,⟨247,?_,-87,?_⟩⟩ <;> norm_num [Row]
  refine ⟨⟨pin,gap,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩,?_⟩
  intro w
  rw [listed_criterion w 47 106 395713 396400 141200 (by decide) (1121/400) (991/353) (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨hw,k,low,high⟩
    have cases : w=401 ∨ w=402 ∨ w=403 ∨ w=404 ∨ w=405 ∨ w=406 ∨ w=407 ∨ w=408 ∨ w=409 ∨ w=410 ∨ w=411 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro rfl; exact ⟨by decide,142,by decide,by decide⟩

end Eleven.Seven
