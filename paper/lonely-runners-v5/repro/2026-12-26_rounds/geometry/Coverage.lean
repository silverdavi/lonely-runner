import Tables
import Search1
import Search2
import Search3
import Search4
import Search5
import Search6
import Search7
import Search8
import Search9
import Search10
import Search11
import Search12
import Search13
import Search14
import Search15
import Search16
import Search17
import Search18
import Search19

namespace Gale
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option linter.style.longLine false

private theorem w_b_1_1_0 : Works 1 1 0 1 :=
  fromBoard b_1_1_0 1 0 1 0xc1000080 (by decide +kernel) r_1_1_0

theorem done_1 : Complete 1 :=
  closeDocket 1 [(1,0,1)] (by decide) (by decide +kernel)
    (     .more w_b_1_1_0 (.nil))

private theorem w_b_2_1_0 : Works 2 1 0 2 :=
  fromBoard b_2_1_0 1 0 2 0x6101003005080 (by decide +kernel) r_2_1_0

private theorem w_b_2_2_0 : Works 2 2 0 1 :=
  fromBoard b_2_2_0 2 0 1 0x1811420001000c0 (by decide +kernel) r_2_2_0

private theorem w_b_2_2_1 : Works 2 2 1 1 :=
  fromBoard b_2_2_1 2 1 1 0x141003000002100 (by decide +kernel) r_2_2_1

theorem done_2 : Complete 2 :=
  closeDocket 2 [(1,0,2),(2,0,1),(2,1,1)] (by decide) (by decide +kernel)
    (     .more w_b_2_1_0 (
     .more w_b_2_2_0 (
     .more w_b_2_2_1 (.nil))))

private theorem w_b_3_1_0 : Works 3 1 0 3 :=
  fromBoard b_3_1_0 1 0 3 0x2471010060c0205080 (by decide +kernel) r_3_1_0

private theorem w_b_3_3_0 : Works 3 3 0 1 :=
  fromBoard b_3_3_0 3 0 1 0x2412031c2000180140100 (by decide +kernel) r_3_3_0

private theorem w_b_3_3_1 : Works 3 3 1 1 :=
  fromBoard b_3_3_1 3 1 1 0x1c1005003000004002180 (by decide +kernel) r_3_3_1

private theorem w_b_3_3_2 : Works 3 3 2 1 :=
  fromBoard b_3_3_2 3 2 1 0x1c1003005000002004180 (by decide +kernel) r_3_3_2

theorem done_3 : Complete 3 :=
  closeDocket 3 [(1,0,3),(3,0,1),(3,1,1),(3,2,1)] (by decide) (by decide +kernel)
    (     .more w_b_3_1_0 (
     .more w_b_3_3_0 (
     .more w_b_3_3_1 (
     .more w_b_3_3_2 (.nil)))))

private theorem w_b_4_1_0 : Works 4 1 0 4 :=
  fromBoard b_4_1_0 1 0 4 0xc28710100918300b205080 (by decide +kernel) r_4_1_0

private theorem w_b_4_2_0 : Works 4 2 0 2 :=
  fromBoard b_4_2_0 2 0 2 0xb1c12860801402440080c0 (by decide +kernel) r_4_2_0

private theorem w_b_4_2_1 : Works 4 2 1 2 :=
  fromBoard b_4_2_1 2 1 2 0xa1810080c0140007089100 (by decide +kernel) r_4_2_1

private theorem w_b_4_4_0 : Works 4 4 0 1 :=
  fromBoard b_4_4_0 4 0 1 0x3012c42832420002001c0180140 (by decide +kernel) r_4_4_0

private theorem w_b_4_4_1 : Works 4 4 1 1 :=
  fromBoard b_4_4_1 4 1 1 0x241007005003000006004002200 (by decide +kernel) r_4_4_1

private theorem w_b_4_4_2 : Works 4 4 2 1 :=
  fromBoard b_4_4_2 4 2 1 0x2810062420050000042000031c0 (by decide +kernel) r_4_4_2

private theorem w_b_4_4_3 : Works 4 4 3 1 :=
  fromBoard b_4_4_3 4 3 1 0x241003005007000002004006200 (by decide +kernel) r_4_4_3

theorem done_4 : Complete 4 :=
  closeDocket 4 [(1,0,4),(2,0,2),(2,1,2),(4,0,1),(4,1,1),(4,2,1),(4,3,1)] (by decide) (by decide +kernel)
    (     .more w_b_4_1_0 (
     .more w_b_4_2_0 (
     .more w_b_4_2_1 (
     .more w_b_4_4_0 (
     .more w_b_4_4_1 (
     .more w_b_4_4_2 (
     .more w_b_4_4_3 (.nil))))))))

private theorem w_b_5_1_0 : Works 5 1 0 5 :=
  fromBoard b_5_1_0 1 0 5 0x3cd28710100c2460c038b205080 (by decide +kernel) r_5_1_0

private theorem w_b_5_5_0 : Works 5 5 0 1 :=
  fromBoard b_5_5_0 5 0 1 0x3c13853443032c20002802402001c0180 (by decide +kernel) r_5_5_0

private theorem w_b_5_5_1 : Works 5 5 1 1 :=
  fromBoard b_5_5_1 5 1 1 0x2c1009007005003000008006004002280 (by decide +kernel) r_5_5_1

private theorem w_b_5_5_2 : Works 5 5 2 1 :=
  fromBoard b_5_5_2 5 2 1 0x2c1007003009005000006002008004280 (by decide +kernel) r_5_5_2

private theorem w_b_5_5_3 : Works 5 5 3 1 :=
  fromBoard b_5_5_3 5 3 1 0x2c1005009003007000004008002006280 (by decide +kernel) r_5_5_3

private theorem w_b_5_5_4 : Works 5 5 4 1 :=
  fromBoard b_5_5_4 5 4 1 0x2c1003005007009000002004006008280 (by decide +kernel) r_5_5_4

theorem done_5 : Complete 5 :=
  closeDocket 5 [(1,0,5),(5,0,1),(5,1,1),(5,2,1),(5,3,1),(5,4,1)] (by decide) (by decide +kernel)
    (     .more w_b_5_1_0 (
     .more w_b_5_5_0 (
     .more w_b_5_5_1 (
     .more w_b_5_5_2 (
     .more w_b_5_5_3 (
     .more w_b_5_5_4 (.nil)))))))

private theorem w_b_6_1_0 : Works 6 1 0 6 :=
  fromBoard b_6_1_0 1 0 6 0x1240d28710100f30918301138b205080 (by decide +kernel) r_6_1_0

private theorem w_b_6_2_0 : Works 6 2 0 3 :=
  fromBoard b_6_2_0 2 0 3 0x40c1c13cb18200a1403891003480c0 (by decide +kernel) r_6_2_0

private theorem w_b_6_2_1 : Works 6 2 1 3 :=
  fromBoard b_6_2_1 2 1 3 0x3cb18100d20300a14000c1c2389100 (by decide +kernel) r_6_2_1

private theorem w_b_6_3_0 : Works 6 3 0 2 :=
  fromBoard b_6_3_0 3 0 2 0x102813c90ce20200700d18030500b100 (by decide +kernel) r_6_3_0

private theorem w_b_6_3_1 : Works 6 3 1 2 :=
  fromBoard b_6_3_1 3 1 2 0xe20100c1402830070002c400908d180 (by decide +kernel) r_6_3_1

private theorem w_b_6_3_2 : Works 6 3 2 2 :=
  fromBoard b_6_3_2 3 2 2 0xe20100a0c030500700024200b10d180 (by decide +kernel) r_6_3_2

private theorem w_b_6_6_0 : Works 6 6 0 1 :=
  fromBoard b_6_6_0 6 0 1 0x4814464053c43833420003002c02802402001c0 (by decide +kernel) r_6_6_0

private theorem w_b_6_6_1 : Works 6 6 1 1 :=
  fromBoard b_6_6_1 6 1 1 0x34100b00900700500300000a008006004002300 (by decide +kernel) r_6_6_1

private theorem w_b_6_6_2 : Works 6 6 2 1 :=
  fromBoard b_6_6_2 6 2 1 0x38100a0063420090050000080043000070032c0 (by decide +kernel) r_6_6_2

private theorem w_b_6_6_3 : Works 6 6 3 1 :=
  fromBoard b_6_6_3 6 3 1 0x3c10093830083420070000063000052c0004280 (by decide +kernel) r_6_6_3

private theorem w_b_6_6_4 : Works 6 6 4 1 :=
  fromBoard b_6_6_4 6 4 1 0x38100600a3420050090000040083000030072c0 (by decide +kernel) r_6_6_4

private theorem w_b_6_6_5 : Works 6 6 5 1 :=
  fromBoard b_6_6_5 6 5 1 0x34100300500700900b00000200400600800a300 (by decide +kernel) r_6_6_5

theorem done_6 : Complete 6 :=
  closeDocket 6 [(1,0,6),(2,0,3),(2,1,3),(3,0,2),(3,1,2),(3,2,2),(6,0,1),(6,1,1),(6,2,1),(6,3,1),(6,4,1),(6,5,1)] (by decide) (by decide +kernel)
    (     .more w_b_6_1_0 (
     .more w_b_6_2_0 (
     .more w_b_6_2_1 (
     .more w_b_6_3_0 (
     .more w_b_6_3_1 (
     .more w_b_6_3_2 (
     .more w_b_6_6_0 (
     .more w_b_6_6_1 (
     .more w_b_6_6_2 (
     .more w_b_6_6_3 (
     .more w_b_6_6_4 (
     .more w_b_6_6_5 (.nil)))))))))))))

private theorem w_b_7_1_0 : Works 7 1 0 7 :=
  fromBoard b_7_1_0 1 0 7 0x55340d2871010123cc2460c051138b205080 (by decide +kernel) r_7_1_0

private theorem w_b_7_7_0 : Works 7 7 0 1 :=
  fromBoard b_7_7_0 7 0 1 0x5415074c64854444033c20003803403002c0280240200 (by decide +kernel) r_7_7_0

private theorem w_b_7_7_1 : Works 7 7 1 1 :=
  fromBoard b_7_7_1 7 1 1 0x3c100d00b00900700500300000c00a008006004002380 (by decide +kernel) r_7_7_1

private theorem w_b_7_7_2 : Works 7 7 2 1 :=
  fromBoard b_7_7_2 7 2 1 0x3c100b00700300d00900500000a00600200c008004380 (by decide +kernel) r_7_7_2

private theorem w_b_7_7_3 : Works 7 7 3 1 :=
  fromBoard b_7_7_3 7 3 1 0x3c100900300b00500d00700000800200a00400c006380 (by decide +kernel) r_7_7_3

private theorem w_b_7_7_4 : Works 7 7 4 1 :=
  fromBoard b_7_7_4 7 4 1 0x3c100700d00500b00300900000600c00400a002008380 (by decide +kernel) r_7_7_4

private theorem w_b_7_7_5 : Works 7 7 5 1 :=
  fromBoard b_7_7_5 7 5 1 0x3c100500900d00300700b00000400800c00200600a380 (by decide +kernel) r_7_7_5

private theorem w_b_7_7_6 : Works 7 7 6 1 :=
  fromBoard b_7_7_6 7 6 1 0x3c100300500700900b00d00000200400600800a00c380 (by decide +kernel) r_7_7_6

theorem done_7 : Complete 7 :=
  closeDocket 7 [(1,0,7),(7,0,1),(7,1,1),(7,2,1),(7,3,1),(7,4,1),(7,5,1),(7,6,1)] (by decide) (by decide +kernel)
    (     .more w_b_7_1_0 (
     .more w_b_7_7_0 (
     .more w_b_7_7_1 (
     .more w_b_7_7_2 (
     .more w_b_7_7_3 (
     .more w_b_7_7_4 (
     .more w_b_7_7_5 (
     .more w_b_7_7_6 (.nil)))))))))

private theorem w_b_8_1_0 : Works 8 1 0 8 :=
  fromBoard b_8_1_0 1 0 8 0x1859340d28710101548f30918301751138b205080 (by decide +kernel) r_8_1_0

private theorem w_b_8_2_0 : Works 8 2 0 4 :=
  fromBoard b_8_2_0 2 0 4 0x1544c1c15102c60803ca1404ce2440123480c0 (by decide +kernel) r_8_2_0

private theorem w_b_8_2_1 : Works 8 2 1 4 :=
  fromBoard b_8_2_1 2 1 4 0x1440b1810123480c03ca140011307093389100 (by decide +kernel) r_8_2_1

private theorem w_b_8_4_0 : Works 8 4 0 2 :=
  fromBoard b_8_4_0 4 0 2 0x1534150c1132c348a0802404480101c03c600e140 (by decide +kernel) r_8_4_0

private theorem w_b_8_4_1 : Works 8 4 1 2 :=
  fromBoard b_8_4_1 4 1 2 0x122810101c038500c0c024000f18034400b091200 (by decide +kernel) r_8_4_1

private theorem w_b_8_4_2 : Works 8 4 2 2 :=
  fromBoard b_8_4_2 4 2 2 0x132c100f19228200e14024000d11120000c0d01c0 (by decide +kernel) r_8_4_2

private theorem w_b_8_4_3 : Works 8 4 3 2 :=
  fromBoard b_8_4_3 4 3 2 0x1228100c0c03850101c024000b08034400f191200 (by decide +kernel) r_8_4_3

private theorem w_b_8_8_0 : Works 8 8 0 1 :=
  fromBoard b_8_8_0 8 0 1 0x6015c85875465054c44834420004003c03803403002c0280240 (by decide +kernel) r_8_8_0

private theorem w_b_8_8_1 : Works 8 8 1 1 :=
  fromBoard b_8_8_1 8 1 1 0x44100f00d00b00900700500300000e00c00a008006004002400 (by decide +kernel) r_8_8_1

private theorem w_b_8_8_2 : Works 8 8 2 1 :=
  fromBoard b_8_8_2 8 2 1 0x48100e00a00644200d00900500000c00800440000b0070033c0 (by decide +kernel) r_8_8_2

private theorem w_b_8_8_3 : Works 8 8 3 1 :=
  fromBoard b_8_8_3 8 3 1 0x44100b00500f00900300d00700000a00400e00800200c006400 (by decide +kernel) r_8_8_3

private theorem w_b_8_8_4 : Works 8 8 4 1 :=
  fromBoard b_8_8_4 8 4 1 0x50100c4c400b48300a4420090000084000073c0006380005340 (by decide +kernel) r_8_8_4

private theorem w_b_8_8_5 : Works 8 8 5 1 :=
  fromBoard b_8_8_5 8 5 1 0x44100700d00300900f00500b00000600c00200800e00400a400 (by decide +kernel) r_8_8_5

private theorem w_b_8_8_6 : Works 8 8 6 1 :=
  fromBoard b_8_8_6 8 6 1 0x48100600a00e44200500900d00000400800c40000300700b3c0 (by decide +kernel) r_8_8_6

private theorem w_b_8_8_7 : Works 8 8 7 1 :=
  fromBoard b_8_8_7 8 7 1 0x44100300500700900b00d00f00000200400600800a00c00e400 (by decide +kernel) r_8_8_7

theorem done_8 : Complete 8 :=
  closeDocket 8 [(1,0,8),(2,0,4),(2,1,4),(4,0,2),(4,1,2),(4,2,2),(4,3,2),(8,0,1),(8,1,1),(8,2,1),(8,3,1),(8,4,1),(8,5,1),(8,6,1),(8,7,1)] (by decide) (by decide +kernel)
    (     .more w_b_8_1_0 (
     .more w_b_8_2_0 (
     .more w_b_8_2_1 (
     .more w_b_8_4_0 (
     .more w_b_8_4_1 (
     .more w_b_8_4_2 (
     .more w_b_8_4_3 (
     .more w_b_8_8_0 (
     .more w_b_8_8_1 (
     .more w_b_8_8_2 (
     .more w_b_8_8_3 (
     .more w_b_8_8_4 (
     .more w_b_8_8_5 (
     .more w_b_8_8_6 (
     .more w_b_8_8_7 (.nil))))))))))))))))

private theorem w_b_9_1_0 : Works 9 1 0 9 :=
  fromBoard b_9_1_0 1 0 9 0x6d959340d2871010185523cc2460c069751138b205080 (by decide +kernel) r_9_1_0

private theorem w_b_9_3_0 : Works 9 3 0 3 :=
  fromBoard b_9_3_0 3 0 3 0x5d128159024354f20200e1c050d1804cc14048b100 (by decide +kernel) r_9_3_0

private theorem w_b_9_3_1 : Works 9 3 1 3 :=
  fromBoard b_9_3_1 3 1 3 0x54f20101330501128300e1c00122c401024250d180 (by decide +kernel) r_9_3_1

private theorem w_b_9_3_2 : Works 9 3 2 3 :=
  fromBoard b_9_3_2 3 2 3 0x54f20101128301330500e1c00102420122c450d180 (by decide +kernel) r_9_3_2

private theorem w_b_9_9_0 : Works 9 9 0 1 :=
  fromBoard b_9_9_0 9 0 1 0x6c16896486075c65855445034c20004804404003c03803403002c0280 (by decide +kernel) r_9_9_0

private theorem w_b_9_9_1 : Works 9 9 1 1 :=
  fromBoard b_9_9_1 9 1 1 0x4c101100f00d00b00900700500300001000e00c00a008006004002480 (by decide +kernel) r_9_9_1

private theorem w_b_9_9_2 : Works 9 9 2 1 :=
  fromBoard b_9_9_2 9 2 1 0x4c100f00b00700301100d00900500000e00a00600201000c008004480 (by decide +kernel) r_9_9_2

private theorem w_b_9_9_3 : Works 9 9 3 1 :=
  fromBoard b_9_9_3 9 3 1 0x54100f00950300e0084c200d00700000c00648000b00544000a004400 (by decide +kernel) r_9_9_3

private theorem w_b_9_9_4 : Works 9 9 4 1 :=
  fromBoard b_9_9_4 9 4 1 0x4c100b00300d00500f00701100900000a00200c00400e006010008480 (by decide +kernel) r_9_9_4

private theorem w_b_9_9_5 : Works 9 9 5 1 :=
  fromBoard b_9_9_5 9 5 1 0x4c100901100700f00500d00300b00000801000600e00400c00200a480 (by decide +kernel) r_9_9_5

private theorem w_b_9_9_6 : Works 9 9 6 1 :=
  fromBoard b_9_9_6 9 6 1 0x54100900f50300800e4c200700d00000600c48000500b44000400a400 (by decide +kernel) r_9_9_6

private theorem w_b_9_9_7 : Works 9 9 7 1 :=
  fromBoard b_9_9_7 9 7 1 0x4c100500900d01100300700b00f00000400800c01000200600a00e480 (by decide +kernel) r_9_9_7

private theorem w_b_9_9_8 : Works 9 9 8 1 :=
  fromBoard b_9_9_8 9 8 1 0x4c100300500700900b00d00f01100000200400600800a00c00e010480 (by decide +kernel) r_9_9_8

theorem done_9 : Complete 9 :=
  closeDocket 9 [(1,0,9),(3,0,3),(3,1,3),(3,2,3),(9,0,1),(9,1,1),(9,2,1),(9,3,1),(9,4,1),(9,5,1),(9,6,1),(9,7,1),(9,8,1)] (by decide) (by decide +kernel)
    (     .more w_b_9_1_0 (
     .more w_b_9_3_0 (
     .more w_b_9_3_1 (
     .more w_b_9_3_2 (
     .more w_b_9_9_0 (
     .more w_b_9_9_1 (
     .more w_b_9_9_2 (
     .more w_b_9_9_3 (
     .more w_b_9_9_4 (
     .more w_b_9_9_5 (
     .more w_b_9_9_6 (
     .more w_b_9_9_7 (
     .more w_b_9_9_8 (.nil))))))))))))))

private theorem w_b_10_1_0 : Works 10 1 0 10 :=
  fromBoard b_10_1_0 1 0 10 0x1e71959340d28710101b61548f30918301d69751138b205080 (by decide +kernel) r_10_1_0

private theorem w_b_10_2_0 : Works 10 2 0 5 :=
  fromBoard b_10_2_0 2 0 5 0x69644c1c165540b1820143ca1406133891005d23480c0 (by decide +kernel) r_10_2_0

private theorem w_b_10_2_1 : Works 10 2 1 5 :=
  fromBoard b_10_2_1 2 1 5 0x65540b18101748d2030143ca14001644c1c2613389100 (by decide +kernel) r_10_2_1

private theorem w_b_10_5_0 : Works 10 5 0 2 :=
  fromBoard b_10_5_0 5 0 2 0x1a40164f1583845cd0d630200b015280509013200487011180 (by decide +kernel) r_10_5_0

private theorem w_b_10_5_1 : Works 10 5 1 2 :=
  fromBoard b_10_5_1 5 1 2 0x1630101424048701014038300b0004c80111803c400d095280 (by decide +kernel) r_10_5_1

private theorem w_b_10_5_2 : Works 10 5 2 2 :=
  fromBoard b_10_5_2 5 2 2 0x163010121c038301424040500b00044600d0804c800f115280 (by decide +kernel) r_10_5_2

private theorem w_b_10_5_3 : Works 10 5 3 2 :=
  fromBoard b_10_5_3 5 3 2 0x1630101014050900e0c048700b0003c4013200342011195280 (by decide +kernel) r_10_5_3

private theorem w_b_10_5_4 : Works 10 5 4 2 :=
  fromBoard b_10_5_4 5 4 2 0x1630100e0c04050121c050900b00034200f100446013215280 (by decide +kernel) r_10_5_4

private theorem w_b_10_10_0 : Works 10 10 0 1 :=
  fromBoard b_10_10_0 10 0 1 0x78174a7096c86876466055c45835420005004c04804404003c03803403002c0 (by decide +kernel) r_10_10_0

private theorem w_b_10_10_1 : Works 10 10 1 1 :=
  fromBoard b_10_10_1 10 1 1 0x54101301100f00d00b00900700500300001201000e00c00a008006004002500 (by decide +kernel) r_10_10_1

private theorem w_b_10_10_2 : Works 10 10 2 1 :=
  fromBoard b_10_10_2 10 2 1 0x58101200e00a00654201100d00900500001000c00800450000f00b0070034c0 (by decide +kernel) r_10_10_2

private theorem w_b_10_10_3 : Works 10 10 3 1 :=
  fromBoard b_10_10_3 10 3 1 0x54100f00900301100b00501300d00700000e00800201000a00401200c006500 (by decide +kernel) r_10_10_3

private theorem w_b_10_10_4 : Works 10 10 4 1 :=
  fromBoard b_10_10_4 10 4 1 0x58100e00601200a54200d00501100900000c00401000850000b00300f0074c0 (by decide +kernel) r_10_10_4

private theorem w_b_10_10_5 : Works 10 10 5 1 :=
  fromBoard b_10_10_5 10 5 1 0x64100f60500e5c400d58300c54200b00000a5000094c0008480007440006400 (by decide +kernel) r_10_10_5

private theorem w_b_10_10_6 : Works 10 10 6 1 :=
  fromBoard b_10_10_6 10 6 1 0x58100a01200600e54200901100500d00000801000400c50000700f00300b4c0 (by decide +kernel) r_10_10_6

private theorem w_b_10_10_7 : Works 10 10 7 1 :=
  fromBoard b_10_10_7 10 7 1 0x54100700d01300500b01100300900f00000600c01200400a01000200800e500 (by decide +kernel) r_10_10_7

private theorem w_b_10_10_8 : Works 10 10 8 1 :=
  fromBoard b_10_10_8 10 8 1 0x58100600a00e01254200500900d01100000400800c01050000300700b00f4c0 (by decide +kernel) r_10_10_8

private theorem w_b_10_10_9 : Works 10 10 9 1 :=
  fromBoard b_10_10_9 10 9 1 0x54100300500700900b00d00f01101300000200400600800a00c00e010012500 (by decide +kernel) r_10_10_9

theorem done_10 : Complete 10 :=
  closeDocket 10 [(1,0,10),(2,0,5),(2,1,5),(5,0,2),(5,1,2),(5,2,2),(5,3,2),(5,4,2),(10,0,1),(10,1,1),(10,2,1),(10,3,1),(10,4,1),(10,5,1),(10,6,1),(10,7,1),(10,8,1),(10,9,1)] (by decide) (by decide +kernel)
    (     .more w_b_10_1_0 (
     .more w_b_10_2_0 (
     .more w_b_10_2_1 (
     .more w_b_10_5_0 (
     .more w_b_10_5_1 (
     .more w_b_10_5_2 (
     .more w_b_10_5_3 (
     .more w_b_10_5_4 (
     .more w_b_10_10_0 (
     .more w_b_10_10_1 (
     .more w_b_10_10_2 (
     .more w_b_10_10_3 (
     .more w_b_10_10_4 (
     .more w_b_10_10_5 (
     .more w_b_10_10_6 (
     .more w_b_10_10_7 (
     .more w_b_10_10_8 (
     .more w_b_10_10_9 (.nil)))))))))))))))))))

private theorem w_b_11_1_0 : Works 11 1 0 11 :=
  fromBoard b_11_1_0 1 0 11 0x85f71959340d28710101e6d85523cc2460c081d69751138b205080 (by decide +kernel) r_11_1_0

private theorem w_b_11_11_0 : Works 11 11 0 1 :=
  fromBoard b_11_11_0 11 0 1 0x84180b7ca7897487076c66856446035c20005805405004c04804404003c0380340300 (by decide +kernel) r_11_11_0

private theorem w_b_11_11_1 : Works 11 11 1 1 :=
  fromBoard b_11_11_1 11 1 1 0x5c101501301100f00d00b00900700500300001401201000e00c00a008006004002580 (by decide +kernel) r_11_11_1

private theorem w_b_11_11_2 : Works 11 11 2 1 :=
  fromBoard b_11_11_2 11 2 1 0x5c101300f00b00700301501100d00900500001200e00a00600201401000c008004580 (by decide +kernel) r_11_11_2

private theorem w_b_11_11_3 : Works 11 11 3 1 :=
  fromBoard b_11_11_3 11 3 1 0x5c101100b00501500f00900301300d00700001000a00401400e00800201200c006580 (by decide +kernel) r_11_11_3

private theorem w_b_11_11_4 : Works 11 11 4 1 :=
  fromBoard b_11_11_4 11 4 1 0x5c100f00701500d00501300b00301100900000e00601400c00401200a002010008580 (by decide +kernel) r_11_11_4

private theorem w_b_11_11_5 : Works 11 11 5 1 :=
  fromBoard b_11_11_5 11 5 1 0x5c100d00300f00501100701300901500b00000c00200e00401000601200801400a580 (by decide +kernel) r_11_11_5

private theorem w_b_11_11_6 : Works 11 11 6 1 :=
  fromBoard b_11_11_6 11 6 1 0x5c100b01500901300701100500f00300d00000a01400801200601000400e00200c580 (by decide +kernel) r_11_11_6

private theorem w_b_11_11_7 : Works 11 11 7 1 :=
  fromBoard b_11_11_7 11 7 1 0x5c100901100300b01300500d01500700f00000801000200a01200400c01400600e580 (by decide +kernel) r_11_11_7

private theorem w_b_11_11_8 : Works 11 11 8 1 :=
  fromBoard b_11_11_8 11 8 1 0x5c100700d01300300900f01500500b01100000600c01200200800e01400400a010580 (by decide +kernel) r_11_11_8

private theorem w_b_11_11_9 : Works 11 11 9 1 :=
  fromBoard b_11_11_9 11 9 1 0x5c100500900d01101500300700b00f01300000400800c01001400200600a00e012580 (by decide +kernel) r_11_11_9

private theorem w_b_11_11_10 : Works 11 11 10 1 :=
  fromBoard b_11_11_10 11 10 1 0x5c100300500700900b00d00f01101301500000200400600800a00c00e010012014580 (by decide +kernel) r_11_11_10

theorem done_11 : Complete 11 :=
  closeDocket 11 [(1,0,11),(11,0,1),(11,1,1),(11,2,1),(11,3,1),(11,4,1),(11,5,1),(11,6,1),(11,7,1),(11,8,1),(11,9,1),(11,10,1)] (by decide) (by decide +kernel)
    (     .more w_b_11_1_0 (
     .more w_b_11_11_0 (
     .more w_b_11_11_1 (
     .more w_b_11_11_2 (
     .more w_b_11_11_3 (
     .more w_b_11_11_4 (
     .more w_b_11_11_5 (
     .more w_b_11_11_6 (
     .more w_b_11_11_7 (
     .more w_b_11_11_8 (
     .more w_b_11_11_9 (
     .more w_b_11_11_10 (.nil)))))))))))))

private theorem w_b_12_1_0 : Works 12 1 0 12 :=
  fromBoard b_12_1_0 1 0 12 0x2489f71959340d28710102179b61548f30918302381d69751138b205080 (by decide +kernel) r_12_1_0

private theorem w_b_12_2_0 : Works 12 2 0 6 :=
  fromBoard b_12_2_0 2 0 6 0x1f6d644c1c179a5502c60806543ca1407584ce24401c5d23480c0 (by decide +kernel) r_12_2_0

private theorem w_b_12_2_1 : Works 12 2 1 6 :=
  fromBoard b_12_2_1 2 1 6 0x1e69540b18101c5d23480c06543ca14001b59130709d613389100 (by decide +kernel) r_12_2_1

private theorem w_b_12_3_0 : Works 12 3 0 4 :=
  fromBoard b_12_3_0 3 0 4 0x1e6112817574090dc58f20201538701b50d18069330501948b100 (by decide +kernel) r_12_3_0

private theorem w_b_12_3_1 : Works 12 3 1 4 :=
  fromBoard b_12_3_1 3 1 4 0x1c58f20101a4cc1406112830153870006522c401740909b50d180 (by decide +kernel) r_12_3_1

private theorem w_b_12_3_2 : Works 12 3 2 4 :=
  fromBoard b_12_3_2 3 2 4 0x1c58f20101844a0c06933050153870005d024201948b11b50d180 (by decide +kernel) r_12_3_2

private theorem w_b_12_4_0 : Works 12 4 0 3 :=
  fromBoard b_12_4_0 4 0 3 0x7963417553047142c36d32820122406912006501c060f1805ce140 (by decide +kernel) r_12_4_0

private theorem w_b_12_4_1 : Works 12 4 1 3 :=
  fromBoard b_12_4_1 4 1 3 0x6d32810194070173850153030122400183c60163440142c2691200 (by decide +kernel) r_12_4_1

private theorem w_b_12_4_2 : Works 12 4 2 3 :=
  fromBoard b_12_4_2 4 2 3 0x7142c10183c66d32820173850122400163446912000153036501c0 (by decide +kernel) r_12_4_2

private theorem w_b_12_4_3 : Works 12 4 3 3 :=
  fromBoard b_12_4_3 4 3 3 0x6d32810153030173850194070122400142c20163440183c6691200 (by decide +kernel) r_12_4_3

private theorem w_b_12_6_0 : Works 12 6 0 2 :=
  fromBoard b_12_6_0 6 0 2 0x1f4c179219d44571011b3c368e08034064c0182c05ca0162405480141c0 (by decide +kernel) r_12_6_0

private theorem w_b_12_6_1 : Works 12 6 1 2 :=
  fromBoard b_12_6_1 6 1 2 0x1a3810182c05890141c04850100c034001728054801318044400f099300 (by decide +kernel) r_12_6_1

private theorem w_b_12_6_2 : Works 12 6 2 2 :=
  fromBoard b_12_6_2 6 2 2 0x1b3c10172804c668e08058901214034001520044464c0005070100d82c0 (by decide +kernel) r_12_6_2

private theorem w_b_12_6_3 : Works 12 6 3 2 :=
  fromBoard b_12_6_3 6 3 2 0x1c40101625b3c301521a3820141c03400131993000121582c0011117280 (by decide +kernel) r_12_6_3

private theorem w_b_12_6_4 : Works 12 6 4 2 :=
  fromBoard b_12_6_4 6 4 2 0x1b3c10131805ca68e08048501624034001110054864c0004030141d82c0 (by decide +kernel) r_12_6_4

private theorem w_b_12_6_5 : Works 12 6 5 2 :=
  fromBoard b_12_6_5 6 5 2 0x1a3810100c04850141c05890182c034000f080444013180548017299300 (by decide +kernel) r_12_6_5

private theorem w_b_12_12_0 : Works 12 12 0 1 :=
  fromBoard b_12_12_0 12 0 1 0x9018cc88b84a8097c87877467056c46836420006005c05805405004c04804404003c0380340 (by decide +kernel) r_12_12_0

private theorem w_b_12_12_1 : Works 12 12 1 1 :=
  fromBoard b_12_12_1 12 1 1 0x64101701501301100f00d00b00900700500300001601401201000e00c00a008006004002600 (by decide +kernel) r_12_12_1

private theorem w_b_12_12_2 : Works 12 12 2 1 :=
  fromBoard b_12_12_2 12 2 1 0x68101601200e00a00664201501100d00900500001401000c00800460001300f00b0070035c0 (by decide +kernel) r_12_12_2

private theorem w_b_12_12_3 : Works 12 12 3 1 :=
  fromBoard b_12_12_3 12 3 1 0x6c101500f00968301400e00864201300d00700001200c00660001100b0055c001000a004580 (by decide +kernel) r_12_12_3

private theorem w_b_12_12_4 : Works 12 12 4 1 :=
  fromBoard b_12_12_4 12 4 1 0x70101400c6c401300b68301200a64201100900001000860000f0075c000e00658000d005540 (by decide +kernel) r_12_12_4

private theorem w_b_12_12_5 : Works 12 12 5 1 :=
  fromBoard b_12_12_5 12 5 1 0x64100f00501300901700d00301100701500b00000e00401200801600c00201000601400a600 (by decide +kernel) r_12_12_5

private theorem w_b_12_12_6 : Works 12 12 6 1 :=
  fromBoard b_12_12_6 12 6 1 0x7810127460117050106c400f68300e64200d00000c60000b5c000a5800095400085000074c0 (by decide +kernel) r_12_12_6

private theorem w_b_12_12_7 : Works 12 12 7 1 :=
  fromBoard b_12_12_7 12 7 1 0x64100b01500701100300d01700901300500f00000a01400601000200c01600801200400e600 (by decide +kernel) r_12_12_7

private theorem w_b_12_12_8 : Works 12 12 8 1 :=
  fromBoard b_12_12_8 12 8 1 0x70100c0146c400b01368300a01264200901100000801060000700f5c000600e58000500d540 (by decide +kernel) r_12_12_8

private theorem w_b_12_12_9 : Works 12 12 9 1 :=
  fromBoard b_12_12_9 12 9 1 0x6c100900f01568300800e01464200700d01300000600c01260000500b0115c000400a010580 (by decide +kernel) r_12_12_9

private theorem w_b_12_12_10 : Works 12 12 10 1 :=
  fromBoard b_12_12_10 12 10 1 0x68100600a00e01201664200500900d01101500000400800c01001460000300700b00f0135c0 (by decide +kernel) r_12_12_10

private theorem w_b_12_12_11 : Works 12 12 11 1 :=
  fromBoard b_12_12_11 12 11 1 0x64100300500700900b00d00f01101301501700000200400600800a00c00e010012014016600 (by decide +kernel) r_12_12_11

theorem done_12 : Complete 12 :=
  closeDocket 12 [(1,0,12),(2,0,6),(2,1,6),(3,0,4),(3,1,4),(3,2,4),(4,0,3),(4,1,3),(4,2,3),(4,3,3),(6,0,2),(6,1,2),(6,2,2),(6,3,2),(6,4,2),(6,5,2),(12,0,1),(12,1,1),(12,2,1),(12,3,1),(12,4,1),(12,5,1),(12,6,1),(12,7,1),(12,8,1),(12,9,1),(12,10,1),(12,11,1)] (by decide) (by decide +kernel)
    (     .more w_b_12_1_0 (
     .more w_b_12_2_0 (
     .more w_b_12_2_1 (
     .more w_b_12_3_0 (
     .more w_b_12_3_1 (
     .more w_b_12_3_2 (
     .more w_b_12_4_0 (
     .more w_b_12_4_1 (
     .more w_b_12_4_2 (
     .more w_b_12_4_3 (
     .more w_b_12_6_0 (
     .more w_b_12_6_1 (
     .more w_b_12_6_2 (
     .more w_b_12_6_3 (
     .more w_b_12_6_4 (
     .more w_b_12_6_5 (
     .more w_b_12_12_0 (
     .more w_b_12_12_1 (
     .more w_b_12_12_2 (
     .more w_b_12_12_3 (
     .more w_b_12_12_4 (
     .more w_b_12_12_5 (
     .more w_b_12_12_6 (
     .more w_b_12_12_7 (
     .more w_b_12_12_8 (
     .more w_b_12_12_9 (
     .more w_b_12_12_10 (
     .more w_b_12_12_11 (.nil)))))))))))))))))))))))))))))

private theorem w_b_13_1_0 : Works 13 1 0 13 :=
  fromBoard b_13_1_0 1 0 13 0x9e589f71959340d28710102485e6d85523cc2460c09a381d69751138b205080 (by decide +kernel) r_13_1_0

private theorem w_b_13_13_0 : Works 13 13 0 1 :=
  fromBoard b_13_13_0 13 0 1 0x9c198d94c90b8ca8898488077c67857447036c20006806406005c05805405004c04804404003c0380 (by decide +kernel) r_13_13_0

private theorem w_b_13_13_1 : Works 13 13 1 1 :=
  fromBoard b_13_13_1 13 1 1 0x6c101901701501301100f00d00b00900700500300001801601401201000e00c00a008006004002680 (by decide +kernel) r_13_13_1

private theorem w_b_13_13_2 : Works 13 13 2 1 :=
  fromBoard b_13_13_2 13 2 1 0x6c101701300f00b00700301901501100d00900500001601200e00a00600201801401000c008004680 (by decide +kernel) r_13_13_2

private theorem w_b_13_13_3 : Works 13 13 3 1 :=
  fromBoard b_13_13_3 13 3 1 0x6c101500f00900301701100b00501901300d00700001400e00800201601000a00401801200c006680 (by decide +kernel) r_13_13_3

private theorem w_b_13_13_4 : Works 13 13 4 1 :=
  fromBoard b_13_13_4 13 4 1 0x6c101300b00301500d00501700f00701901100900001200a00201400c00401600e006018010008680 (by decide +kernel) r_13_13_4

private theorem w_b_13_13_5 : Works 13 13 5 1 :=
  fromBoard b_13_13_5 13 5 1 0x6c101100701700d00301300901900f00501500b00001000601600c00201200801800e00401400a680 (by decide +kernel) r_13_13_5

private theorem w_b_13_13_6 : Works 13 13 6 1 :=
  fromBoard b_13_13_6 13 6 1 0x6c100f00301100501300701500901700b01900d00000e00201000401200601400801600a01800c680 (by decide +kernel) r_13_13_6

private theorem w_b_13_13_7 : Works 13 13 7 1 :=
  fromBoard b_13_13_7 13 7 1 0x6c100d01900b01700901500701300501100300f00000c01800a01600801400601200401000200e680 (by decide +kernel) r_13_13_7

private theorem w_b_13_13_8 : Works 13 13 8 1 :=
  fromBoard b_13_13_8 13 8 1 0x6c100b01500500f01900901300300d01700701100000a01400400e01800801200200c016006010680 (by decide +kernel) r_13_13_8

private theorem w_b_13_13_9 : Works 13 13 9 1 :=
  fromBoard b_13_13_9 13 9 1 0x6c100901101900700f01700500d01500300b01300000801001800600e01600400c01400200a012680 (by decide +kernel) r_13_13_9

private theorem w_b_13_13_10 : Works 13 13 10 1 :=
  fromBoard b_13_13_10 13 10 1 0x6c100700d01301900500b01101700300900f01500000600c01201800400a01001600200800e014680 (by decide +kernel) r_13_13_10

private theorem w_b_13_13_11 : Works 13 13 11 1 :=
  fromBoard b_13_13_11 13 11 1 0x6c100500900d01101501900300700b00f01301700000400800c01001401800200600a00e012016680 (by decide +kernel) r_13_13_11

private theorem w_b_13_13_12 : Works 13 13 12 1 :=
  fromBoard b_13_13_12 13 12 1 0x6c100300500700900b00d00f01101301501701900000200400600800a00c00e010012014016018680 (by decide +kernel) r_13_13_12

theorem done_13 : Complete 13 :=
  closeDocket 13 [(1,0,13),(13,0,1),(13,1,1),(13,2,1),(13,3,1),(13,4,1),(13,5,1),(13,6,1),(13,7,1),(13,8,1),(13,9,1),(13,10,1),(13,11,1),(13,12,1)] (by decide) (by decide +kernel)
    (     .more w_b_13_1_0 (
     .more w_b_13_13_0 (
     .more w_b_13_13_1 (
     .more w_b_13_13_2 (
     .more w_b_13_13_3 (
     .more w_b_13_13_4 (
     .more w_b_13_13_5 (
     .more w_b_13_13_6 (
     .more w_b_13_13_7 (
     .more w_b_13_13_8 (
     .more w_b_13_13_9 (
     .more w_b_13_13_10 (
     .more w_b_13_13_11 (
     .more w_b_13_13_12 (.nil)))))))))))))))

private theorem w_b_14_1_0 : Works 14 1 0 14 :=
  fromBoard b_14_1_0 1 0 14 0x2aa2589f71959340d28710102792179b61548f3091830299a381d69751138b205080 (by decide +kernel) r_14_1_0

private theorem w_b_14_2_0 : Works 14 2 0 7 :=
  fromBoard b_14_2_0 2 0 7 0x9206d644c1c18df69540b18201e6543ca14089d61338910085c5d23480c0 (by decide +kernel) r_14_2_0

private theorem w_b_14_2_1 : Works 14 2 1 7 :=
  fromBoard b_14_2_1 2 1 7 0x8df69540b18102171748d20301e6543ca1400206d644c1c289d613389100 (by decide +kernel) r_14_2_1

private theorem w_b_14_7_0 : Works 14 7 0 2 :=
  fromBoard b_14_7_0 7 0 2 0x245818d51e25068531604847d10de40200f01d38070d01b30068b019280609017200 (by decide +kernel) r_14_7_0

private theorem w_b_14_7_1 : Works 14 7 1 2 :=
  fromBoard b_14_7_1 7 1 2 0x1e40101c34068b01824058701414048300f0006cc0192805c80151804c401109d380 (by decide +kernel) r_14_7_1

private theorem w_b_14_7_2 : Works 14 7 2 2 :=
  fromBoard b_14_7_2 7 2 2 0x1e40101a2c05870120c070d01824050500f00064a01518044201b3005c801311d380 (by decide +kernel) r_14_7_2

private theorem w_b_14_7_3 : Works 14 7 3 2 :=
  fromBoard b_14_7_3 7 3 2 0x1e40101824048301a2c050501c34058700f0005c801108064a0131006cc01519d380 (by decide +kernel) r_14_7_3

private theorem w_b_14_7_4 : Works 14 7 4 2 :=
  fromBoard b_14_7_4 7 4 2 0x1e4010161c070d01414068b0120c060900f00054601b3004c401928044201721d380 (by decide +kernel) r_14_7_4

private theorem w_b_14_7_5 : Works 14 7 5 2 :=
  fromBoard b_14_7_5 7 5 2 0x1e40101414060901c3404830161c068b00f0004c40172006cc01108054601929d380 (by decide +kernel) r_14_7_5

private theorem w_b_14_7_6 : Works 14 7 6 2 :=
  fromBoard b_14_7_6 7 6 2 0x1e4010120c05050161c060901a2c070d00f00044201310054601720064a01b31d380 (by decide +kernel) r_14_7_6

private theorem w_b_14_14_0 : Works 14 14 0 1 :=
  fromBoard b_14_14_0 14 0 1 0xa81a4ea0d9cc98b94a9098c88878468057c47837420007006c06806406005c05805405004c04804404003c0 (by decide +kernel) r_14_14_0

private theorem w_b_14_14_1 : Works 14 14 1 1 :=
  fromBoard b_14_14_1 14 1 1 0x74101b01901701501301100f00d00b00900700500300001a01801601401201000e00c00a008006004002700 (by decide +kernel) r_14_14_1

private theorem w_b_14_14_2 : Works 14 14 2 1 :=
  fromBoard b_14_14_2 14 2 1 0x78101a01601200e00a00674201901501100d00900500001801401000c00800470001701300f00b0070036c0 (by decide +kernel) r_14_14_2

private theorem w_b_14_14_3 : Works 14 14 3 1 :=
  fromBoard b_14_14_3 14 3 1 0x74101701100b00501b01500f00900301901300d00700001601000a00401a01400e00800201801200c006700 (by decide +kernel) r_14_14_3

private theorem w_b_14_14_4 : Works 14 14 4 1 :=
  fromBoard b_14_14_4 14 4 1 0x78101600e00601a01200a74201500d00501901100900001400c00401801000870001300b00301700f0076c0 (by decide +kernel) r_14_14_4

private theorem w_b_14_14_5 : Works 14 14 5 1 :=
  fromBoard b_14_14_5 14 5 1 0x74101300901b01100701900f00501700d00301500b00001200801a01000601800e00401600c00201400a700 (by decide +kernel) r_14_14_5

private theorem w_b_14_14_6 : Works 14 14 6 1 :=
  fromBoard b_14_14_6 14 6 1 0x78101200601600a01a00e74201100501500901900d00001000401400801800c70000f00301300701700b6c0 (by decide +kernel) r_14_14_6

private theorem w_b_14_14_7 : Works 14 14 7 1 :=
  fromBoard b_14_14_7 14 7 1 0x8c10158870148460138050127c401178301074200f00000e70000d6c000c68000b64000a6000095c0008580 (by decide +kernel) r_14_14_7

private theorem w_b_14_14_8 : Works 14 14 8 1 :=
  fromBoard b_14_14_8 14 8 1 0x78100e01a00a01600601274200d01900901500501100000c01800801400401070000b01700701300300f6c0 (by decide +kernel) r_14_14_8

private theorem w_b_14_14_9 : Works 14 14 9 1 :=
  fromBoard b_14_14_9 14 9 1 0x74100b01500300d01700500f01900701101b00901300000a01400200c01600400e01800601001a008012700 (by decide +kernel) r_14_14_9

private theorem w_b_14_14_10 : Works 14 14 10 1 :=
  fromBoard b_14_14_10 14 10 1 0x78100a01201a00600e01674200901101900500d01500000801001800400c01470000700f01700300b0136c0 (by decide +kernel) r_14_14_10

private theorem w_b_14_14_11 : Works 14 14 11 1 :=
  fromBoard b_14_14_11 14 11 1 0x74100700d01301900300900f01501b00500b01101700000600c01201800200800e01401a00400a010016700 (by decide +kernel) r_14_14_11

private theorem w_b_14_14_12 : Works 14 14 12 1 :=
  fromBoard b_14_14_12 14 12 1 0x78100600a00e01201601a74200500900d01101501900000400800c01001401870000300700b00f0130176c0 (by decide +kernel) r_14_14_12

private theorem w_b_14_14_13 : Works 14 14 13 1 :=
  fromBoard b_14_14_13 14 13 1 0x74100300500700900b00d00f01101301501701901b00000200400600800a00c00e01001201401601801a700 (by decide +kernel) r_14_14_13

theorem done_14 : Complete 14 :=
  closeDocket 14 [(1,0,14),(2,0,7),(2,1,7),(7,0,2),(7,1,2),(7,2,2),(7,3,2),(7,4,2),(7,5,2),(7,6,2),(14,0,1),(14,1,1),(14,2,1),(14,3,1),(14,4,1),(14,5,1),(14,6,1),(14,7,1),(14,8,1),(14,9,1),(14,10,1),(14,11,1),(14,12,1),(14,13,1)] (by decide) (by decide +kernel)
    (     .more w_b_14_1_0 (
     .more w_b_14_2_0 (
     .more w_b_14_2_1 (
     .more w_b_14_7_0 (
     .more w_b_14_7_1 (
     .more w_b_14_7_2 (
     .more w_b_14_7_3 (
     .more w_b_14_7_4 (
     .more w_b_14_7_5 (
     .more w_b_14_7_6 (
     .more w_b_14_14_0 (
     .more w_b_14_14_1 (
     .more w_b_14_14_2 (
     .more w_b_14_14_3 (
     .more w_b_14_14_4 (
     .more w_b_14_14_5 (
     .more w_b_14_14_6 (
     .more w_b_14_14_7 (
     .more w_b_14_14_8 (
     .more w_b_14_14_9 (
     .more w_b_14_14_10 (
     .more w_b_14_14_11 (
     .more w_b_14_14_12 (
     .more w_b_14_14_13 (.nil)))))))))))))))))))))))))

private theorem w_b_15_1_0 : Works 15 1 0 15 :=
  fromBoard b_15_1_0 1 0 15 0xb6ba2589f71959340d28710102a9e485e6d85523cc2460c0b299a381d69751138b205080 (by decide +kernel) r_15_1_0

private theorem w_b_15_3_0 : Works 15 3 0 5 :=
  fromBoard b_15_3_0 3 0 5 0x95f61128191e5d02438dd58f20201c54e1c089b50d18085a4cc14081948b100 (by decide +kernel) r_15_3_0

private theorem w_b_15_3_1 : Works 15 3 1 5 :=
  fromBoard b_15_3_1 3 1 5 0x8dd58f20102169330501f61128301c54e1c00206522c401e5d024289b50d180 (by decide +kernel) r_15_3_1

private theorem w_b_15_3_2 : Works 15 3 2 5 :=
  fromBoard b_15_3_2 3 2 5 0x8dd58f20101f61128302169330501c54e1c001e5d02420206522c489b50d180 (by decide +kernel) r_15_3_2

private theorem w_b_15_5_0 : Works 15 5 0 3 :=
  fromBoard b_15_5_0 5 0 3 0x95b40191a3c58d93848983438573020162c08152807d42407932007521c0711180 (by decide +kernel) r_15_5_0

private theorem w_b_15_5_1 : Works 15 5 1 3 :=
  fromBoard b_15_5_1 5 1 3 0x85730101f50901d48701b4050193830162c001e4c801c44601a3c4018342815280 (by decide +kernel) r_15_5_1

private theorem w_b_15_5_2 : Works 15 5 2 3 :=
  fromBoard b_15_5_2 5 2 3 0x85730101d48701938301f50901b4050162c001c44601834201e4c801a3c4815280 (by decide +kernel) r_15_5_2

private theorem w_b_15_5_3 : Works 15 5 3 3 :=
  fromBoard b_15_5_3 5 3 3 0x85730101b40501f50901938301d4870162c001a3c401e4c801834201c446815280 (by decide +kernel) r_15_5_3

private theorem w_b_15_5_4 : Works 15 5 4 3 :=
  fromBoard b_15_5_4 5 4 3 0x85730101938301b40501d48701f5090162c001834201a3c401c44601e4c8815280 (by decide +kernel) r_15_5_4

private theorem w_b_15_15_0 : Works 15 15 0 1 :=
  fromBoard b_15_15_0 15 0 1 0xb41b0facea8da4ca0b9ca9899489078c68858448037c20007807407006c06806406005c05805405004c0480440400 (by decide +kernel) r_15_15_0

private theorem w_b_15_15_1 : Works 15 15 1 1 :=
  fromBoard b_15_15_1 15 1 1 0x7c101d01b01901701501301100f00d00b00900700500300001c01a01801601401201000e00c00a008006004002780 (by decide +kernel) r_15_15_1

private theorem w_b_15_15_2 : Works 15 15 2 1 :=
  fromBoard b_15_15_2 15 2 1 0x7c101b01701300f00b00700301d01901501100d00900500001a01601200e00a00600201c01801401000c008004780 (by decide +kernel) r_15_15_2

private theorem w_b_15_15_3 : Works 15 15 3 1 :=
  fromBoard b_15_15_3 15 3 1 0x84101b01500f00980301a01400e0087c201901300d00700001801200c00678001701100b00574001601000a004700 (by decide +kernel) r_15_15_3

private theorem w_b_15_15_4 : Works 15 15 4 1 :=
  fromBoard b_15_15_4 15 4 1 0x7c101700f00701d01500d00501b01300b00301901100900001600e00601c01400c00401a01200a002018010008780 (by decide +kernel) r_15_15_4

private theorem w_b_15_15_5 : Works 15 15 5 1 :=
  fromBoard b_15_15_5 15 5 1 0x8c101900f88501800e84401700d80301600c7c201500b00001400a7800130097400120087000110076c0010006680 (by decide +kernel) r_15_15_5

private theorem w_b_15_15_6 : Works 15 15 6 1 :=
  fromBoard b_15_15_6 15 6 1 0x84101500901b00f80301400801a00e7c201300701900d00001200601800c78001100501700b74001000401600a700 (by decide +kernel) r_15_15_6

private theorem w_b_15_15_7 : Works 15 15 7 1 :=
  fromBoard b_15_15_7 15 7 1 0x7c101100301300501500701700901900b01b00d01d00f00001000201200401400601600801800a01a00c01c00e780 (by decide +kernel) r_15_15_7

private theorem w_b_15_15_8 : Works 15 15 8 1 :=
  fromBoard b_15_15_8 15 8 1 0x7c100f01d00d01b00b01900901700701500501300301100000e01c00c01a00a018008016006014004012002010780 (by decide +kernel) r_15_15_8

private theorem w_b_15_15_9 : Works 15 15 9 1 :=
  fromBoard b_15_15_9 15 9 1 0x84100f01b00901580300e01a0080147c200d01900701300000c01800601278000b01700501174000a016004010700 (by decide +kernel) r_15_15_9

private theorem w_b_15_15_10 : Works 15 15 10 1 :=
  fromBoard b_15_15_10 15 10 1 0x8c100f01988500e01884400d01780300c0167c200b01500000a0147800090137400080127000070116c0006010680 (by decide +kernel) r_15_15_10

private theorem w_b_15_15_11 : Works 15 15 11 1 :=
  fromBoard b_15_15_11 15 11 1 0x7c100901101900300b01301b00500d01501d00700f01700000801001800200a01201a00400c01401c00600e016780 (by decide +kernel) r_15_15_11

private theorem w_b_15_15_12 : Works 15 15 12 1 :=
  fromBoard b_15_15_12 15 12 1 0x84100900f01501b80300800e01401a7c200700d01301900000600c01201878000500b01101774000400a010016700 (by decide +kernel) r_15_15_12

private theorem w_b_15_15_13 : Works 15 15 13 1 :=
  fromBoard b_15_15_13 15 13 1 0x7c100500900d01101501901d00300700b00f01301701b00000400800c01001401801c00200600a00e01201601a780 (by decide +kernel) r_15_15_13

private theorem w_b_15_15_14 : Works 15 15 14 1 :=
  fromBoard b_15_15_14 15 14 1 0x7c100300500700900b00d00f01101301501701901b01d00000200400600800a00c00e01001201401601801a01c780 (by decide +kernel) r_15_15_14

theorem done_15 : Complete 15 :=
  closeDocket 15 [(1,0,15),(3,0,5),(3,1,5),(3,2,5),(5,0,3),(5,1,3),(5,2,3),(5,3,3),(5,4,3),(15,0,1),(15,1,1),(15,2,1),(15,3,1),(15,4,1),(15,5,1),(15,6,1),(15,7,1),(15,8,1),(15,9,1),(15,10,1),(15,11,1),(15,12,1),(15,13,1),(15,14,1)] (by decide) (by decide +kernel)
    (     .more w_b_15_1_0 (
     .more w_b_15_3_0 (
     .more w_b_15_3_1 (
     .more w_b_15_3_2 (
     .more w_b_15_5_0 (
     .more w_b_15_5_1 (
     .more w_b_15_5_2 (
     .more w_b_15_5_3 (
     .more w_b_15_5_4 (
     .more w_b_15_15_0 (
     .more w_b_15_15_1 (
     .more w_b_15_15_2 (
     .more w_b_15_15_3 (
     .more w_b_15_15_4 (
     .more w_b_15_15_5 (
     .more w_b_15_15_6 (
     .more w_b_15_15_7 (
     .more w_b_15_15_8 (
     .more w_b_15_15_9 (
     .more w_b_15_15_10 (
     .more w_b_15_15_11 (
     .more w_b_15_15_12 (
     .more w_b_15_15_13 (
     .more w_b_15_15_14 (.nil)))))))))))))))))))))))))

private theorem w_b_16_1_0 : Works 16 1 0 16 :=
  fromBoard b_16_1_0 1 0 16 0x30baba2589f71959340d28710102daa792179b61548f30918302fb299a381d69751138b205080 (by decide +kernel) r_16_1_0

private theorem w_b_16_2_0 : Works 16 2 0 8 :=
  fromBoard b_16_2_0 2 0 8 0x299606d644c1c1a247da5502c60808de6543ca1409e27584ce24402685c5d23480c0 (by decide +kernel) r_16_2_0

private theorem w_b_16_2_1 : Works 16 2 1 8 :=
  fromBoard b_16_2_1 2 1 8 0x2891f69540b18102685c5d23480c08de6543ca14002581b5913070a789d613389100 (by decide +kernel) r_16_2_1

private theorem w_b_16_4_0 : Works 16 4 0 4 :=
  fromBoard b_16_4_0 4 0 4 0x277d634199e54c1257542c391c4ca0806d22408da4480226501c08583c60205ce140 (by decide +kernel) r_16_4_0

private theorem w_b_16_4_1 : Works 16 4 1 4 :=
  fromBoard b_16_4_1 4 1 4 0x247132810226501c081738501e54c0c06d224002160f1807d634401d50b0a3691200 (by decide +kernel) r_16_4_1

private theorem w_b_16_4_2 : Works 16 4 2 4 :=
  fromBoard b_16_4_2 4 2 4 0x257542c102160f1a47132820205ce1406d224001f58d12369120001e54c0e26501c0 (by decide +kernel) r_16_4_2

private theorem w_b_16_4_3 : Works 16 4 3 4 :=
  fromBoard b_16_4_3 4 3 4 0x2471328101e54c0c08173850226501c06d224001d50b0807d634402160f1a3691200 (by decide +kernel) r_16_4_3

private theorem w_b_16_8_0 : Works 16 8 0 2 :=
  fromBoard b_16_8_0 8 0 2 0x29641a182275c79961a55459141234c38920804408500203c07ce01e34074c01c2c06ca01a240 (by decide +kernel) r_16_8_0

private theorem w_b_16_8_1 : Works 16 8 1 2 :=
  fromBoard b_16_8_1 8 1 2 0x224810203c078d01c2c06890181c05850140c044001f38074c01b2806480171805440130a1400 (by decide +kernel) r_16_8_1

private theorem w_b_16_8_2 : Works 16 8 2 2 :=
  fromBoard b_16_8_2 8 2 2 0x234c101f3806ca0171a248201e34068901614044001d30064801512140001c2c06070140e03c0 (by decide +kernel) r_16_8_2

private theorem w_b_16_8_3 : Works 16 8 3 2 :=
  fromBoard b_16_8_3 8 3 2 0x2248101c2c05850203c06890140c078d0181c044001b28054401f38064801308074c0171a1400 (by decide +kernel) r_16_8_3

private theorem w_b_16_8_4 : Works 16 8 4 2 :=
  fromBoard b_16_8_4 8 4 2 0x2554101d32450401c2e34c301b2a248201a2404400192214000181e03c001719f38001615e340 (by decide +kernel) r_16_8_4

private theorem w_b_16_8_5 : Works 16 8 5 2 :=
  fromBoard b_16_8_5 8 5 2 0x224810181c078d0140c06890203c058501c2c044001718074c01308064801f38054401b2a1400 (by decide +kernel) r_16_8_5

private theorem w_b_16_8_6 : Works 16 8 6 2 :=
  fromBoard b_16_8_6 8 6 2 0x234c10171806ca01f3a248201614068901e34044001510064801d3214000140c060701c2e03c0 (by decide +kernel) r_16_8_6

private theorem w_b_16_8_7 : Works 16 8 7 2 :=
  fromBoard b_16_8_7 8 7 2 0x224810140c05850181c068901c2c078d0203c044001308054401718064801b28074c01f3a1400 (by decide +kernel) r_16_8_7

private theorem w_b_16_16_0 : Works 16 16 0 1 :=
  fromBoard b_16_16_0 16 0 1 0xc01bd0b8fb4eb0dacca8ba4aa099c89879469058c48838420008007c07807407006c06806406005c05805405004c0480440 (by decide +kernel) r_16_16_0

private theorem w_b_16_16_1 : Works 16 16 1 1 :=
  fromBoard b_16_16_1 16 1 1 0x84101f01d01b01901701501301100f00d00b00900700500300001e01c01a01801601401201000e00c00a008006004002800 (by decide +kernel) r_16_16_1

private theorem w_b_16_16_2 : Works 16 16 2 1 :=
  fromBoard b_16_16_2 16 2 1 0x88101e01a01601200e00a00684201d01901501100d00900500001c01801401000c00800480001b01701300f00b0070037c0 (by decide +kernel) r_16_16_2

private theorem w_b_16_16_3 : Works 16 16 3 1 :=
  fromBoard b_16_16_3 16 3 1 0x84101b01500f00900301d01701100b00501f01901300d00700001a01400e00800201c01601000a00401e01801200c006800 (by decide +kernel) r_16_16_3

private theorem w_b_16_16_4 : Works 16 16 4 1 :=
  fromBoard b_16_16_4 16 4 1 0x90101c01400c8c401b01300b88301a01200a84201901100900001801000880001700f0077c001600e00678001500d005740 (by decide +kernel) r_16_16_4

private theorem w_b_16_16_5 : Works 16 16 5 1 :=
  fromBoard b_16_16_5 16 5 1 0x84101700d00301900f00501b01100701d01300901f01500b00001600c00201800e00401a01000601c01200801e01400a800 (by decide +kernel) r_16_16_5

private theorem w_b_16_16_6 : Works 16 16 6 1 :=
  fromBoard b_16_16_6 16 6 1 0x88101600a01e01200601a00e84201500901d01100501900d00001400801c01000401800c80001300701b00f00301700b7c0 (by decide +kernel) r_16_16_6

private theorem w_b_16_16_7 : Works 16 16 7 1 :=
  fromBoard b_16_16_7 16 7 1 0x84101300501700901b00d01f01100301500701900b01d00f00001200401600801a00c01e01000201400601800a01c00e800 (by decide +kernel) r_16_16_7

private theorem w_b_16_16_8 : Works 16 16 8 1 :=
  fromBoard b_16_16_8 16 8 1 0xa010189c80179870169460159050148c401388301284201100001080000f7c000e78000d74000c70000b6c000a680009640 (by decide +kernel) r_16_16_8

private theorem w_b_16_16_9 : Works 16 16 9 1 :=
  fromBoard b_16_16_9 16 9 1 0x84100f01d00b01900701500301101f00d01b00901700501300000e01c00a01800601400201001e00c01a008016004012800 (by decide +kernel) r_16_16_9

private theorem w_b_16_16_10 : Works 16 16 10 1 :=
  fromBoard b_16_16_10 16 10 1 0x88100e01a00601201e00a01684200d01900501101d00901500000c01800401001c00801480000b01700300f01b0070137c0 (by decide +kernel) r_16_16_10

private theorem w_b_16_16_11 : Works 16 16 11 1 :=
  fromBoard b_16_16_11 16 11 1 0x84100b01501f00901301d00701101b00500f01900300d01700000a01401e00801201c00601001a00400e01800200c016800 (by decide +kernel) r_16_16_11

private theorem w_b_16_16_12 : Works 16 16 12 1 :=
  fromBoard b_16_16_12 16 12 1 0x90100c01401c8c400b01301b88300a01201a84200901101900000801001880000700f0177c000600e01678000500d015740 (by decide +kernel) r_16_16_12

private theorem w_b_16_16_13 : Works 16 16 13 1 :=
  fromBoard b_16_16_13 16 13 1 0x84100700d01301901f00500b01101701d00300900f01501b00000600c01201801e00400a01001601c00200800e01401a800 (by decide +kernel) r_16_16_13

private theorem w_b_16_16_14 : Works 16 16 14 1 :=
  fromBoard b_16_16_14 16 14 1 0x88100600a00e01201601a01e84200500900d01101501901d00000400800c01001401801c80000300700b00f01301701b7c0 (by decide +kernel) r_16_16_14

private theorem w_b_16_16_15 : Works 16 16 15 1 :=
  fromBoard b_16_16_15 16 15 1 0x84100300500700900b00d00f01101301501701901b01d01f00000200400600800a00c00e01001201401601801a01c01e800 (by decide +kernel) r_16_16_15

theorem done_16 : Complete 16 :=
  closeDocket 16 [(1,0,16),(2,0,8),(2,1,8),(4,0,4),(4,1,4),(4,2,4),(4,3,4),(8,0,2),(8,1,2),(8,2,2),(8,3,2),(8,4,2),(8,5,2),(8,6,2),(8,7,2),(16,0,1),(16,1,1),(16,2,1),(16,3,1),(16,4,1),(16,5,1),(16,6,1),(16,7,1),(16,8,1),(16,9,1),(16,10,1),(16,11,1),(16,12,1),(16,13,1),(16,14,1),(16,15,1)] (by decide) (by decide +kernel)
    (     .more w_b_16_1_0 (
     .more w_b_16_2_0 (
     .more w_b_16_2_1 (
     .more w_b_16_4_0 (
     .more w_b_16_4_1 (
     .more w_b_16_4_2 (
     .more w_b_16_4_3 (
     .more w_b_16_8_0 (
     .more w_b_16_8_1 (
     .more w_b_16_8_2 (
     .more w_b_16_8_3 (
     .more w_b_16_8_4 (
     .more w_b_16_8_5 (
     .more w_b_16_8_6 (
     .more w_b_16_8_7 (
     .more w_b_16_16_0 (
     .more w_b_16_16_1 (
     .more w_b_16_16_2 (
     .more w_b_16_16_3 (
     .more w_b_16_16_4 (
     .more w_b_16_16_5 (
     .more w_b_16_16_6 (
     .more w_b_16_16_7 (
     .more w_b_16_16_8 (
     .more w_b_16_16_9 (
     .more w_b_16_16_10 (
     .more w_b_16_16_11 (
     .more w_b_16_16_12 (
     .more w_b_16_16_13 (
     .more w_b_16_16_14 (
     .more w_b_16_16_15 (.nil))))))))))))))))))))))))))))))))

private theorem w_b_17_1_0 : Works 17 1 0 17 :=
  fromBoard b_17_1_0 1 0 17 0xcf1baba2589f71959340d287101030b6a9e485e6d85523cc2460c0cafb299a381d69751138b205080 (by decide +kernel) r_17_1_0

private theorem w_b_17_17_0 : Works 17 17 0 1 :=
  fromBoard b_17_17_0 17 0 1 0xcc1c91c50c0fbceb8db4cb0bacaa89a48a079c69859449038c20008808408007c07807407006c06806406005c05805405004c0480 (by decide +kernel) r_17_17_0

private theorem w_b_17_17_1 : Works 17 17 1 1 :=
  fromBoard b_17_17_1 17 1 1 0x8c102101f01d01b01901701501301100f00d00b00900700500300002001e01c01a01801601401201000e00c00a008006004002880 (by decide +kernel) r_17_17_1

private theorem w_b_17_17_2 : Works 17 17 2 1 :=
  fromBoard b_17_17_2 17 2 1 0x8c101f01b01701300f00b00700302101d01901501100d00900500001e01a01601200e00a00600202001c01801401000c008004880 (by decide +kernel) r_17_17_2

private theorem w_b_17_17_3 : Works 17 17 3 1 :=
  fromBoard b_17_17_3 17 3 1 0x8c101d01701100b00502101b01500f00900301f01901300d00700001c01601000a00402001a01400e00800201e01801200c006880 (by decide +kernel) r_17_17_3

private theorem w_b_17_17_4 : Works 17 17 4 1 :=
  fromBoard b_17_17_4 17 4 1 0x8c101b01300b00301d01500d00501f01700f00702101901100900001a01200a00201c01400c00401e01600e006020018010008880 (by decide +kernel) r_17_17_4

private theorem w_b_17_17_5 : Works 17 17 5 1 :=
  fromBoard b_17_17_5 17 5 1 0x8c101900f00501d01300902101700d00301b01100701f01500b00001800e00401c01200802001600c00201a01000601e01400a880 (by decide +kernel) r_17_17_5

private theorem w_b_17_17_6 : Works 17 17 6 1 :=
  fromBoard b_17_17_6 17 6 1 0x8c101700b02101500901f01300701d01100501b00f00301900d00001600a02001400801e01200601c01000401a00e00201800c880 (by decide +kernel) r_17_17_6

private theorem w_b_17_17_7 : Works 17 17 7 1 :=
  fromBoard b_17_17_7 17 7 1 0x8c101500701b00d02101300501900b01f01100301700901d00f00001400601a00c02001200401800a01e01000201600801c00e880 (by decide +kernel) r_17_17_7

private theorem w_b_17_17_8 : Works 17 17 8 1 :=
  fromBoard b_17_17_8 17 8 1 0x8c101300301500501700701900901b00b01d00d01f00f02101100001200201400401600601800801a00a01c00c01e00e020010880 (by decide +kernel) r_17_17_8

private theorem w_b_17_17_9 : Works 17 17 9 1 :=
  fromBoard b_17_17_9 17 9 1 0x8c101102100f01f00d01d00b01b00901900701700501500301300001002000e01e00c01c00a01a008018006016004014002012880 (by decide +kernel) r_17_17_9

private theorem w_b_17_17_10 : Works 17 17 10 1 :=
  fromBoard b_17_17_10 17 10 1 0x8c100f01d00901700301101f00b01900501302100d01b00701500000e01c00801600201001e00a01800401202000c01a006014880 (by decide +kernel) r_17_17_10

private theorem w_b_17_17_11 : Works 17 17 11 1 :=
  fromBoard b_17_17_11 17 11 1 0x8c100d01900300f01b00501101d00701301f00901502100b01700000c01800200e01a00401001c00601201e00801402000a016880 (by decide +kernel) r_17_17_11

private theorem w_b_17_17_12 : Works 17 17 12 1 :=
  fromBoard b_17_17_12 17 12 1 0x8c100b01501f00701101b00300d01702100901301d00500f01900000a01401e00601001a00200c01602000801201c00400e018880 (by decide +kernel) r_17_17_12

private theorem w_b_17_17_13 : Works 17 17 13 1 :=
  fromBoard b_17_17_13 17 13 1 0x8c100901101902100700f01701f00500d01501d00300b01301b00000801001802000600e01601e00400c01401c00200a01201a880 (by decide +kernel) r_17_17_13

private theorem w_b_17_17_14 : Works 17 17 14 1 :=
  fromBoard b_17_17_14 17 14 1 0x8c100700d01301901f00300900f01501b02100500b01101701d00000600c01201801e00200800e01401a02000400a01001601c880 (by decide +kernel) r_17_17_14

private theorem w_b_17_17_15 : Works 17 17 15 1 :=
  fromBoard b_17_17_15 17 15 1 0x8c100500900d01101501901d02100300700b00f01301701b01f00000400800c01001401801c02000200600a00e01201601a01e880 (by decide +kernel) r_17_17_15

private theorem w_b_17_17_16 : Works 17 17 16 1 :=
  fromBoard b_17_17_16 17 16 1 0x8c100300500700900b00d00f01101301501701901b01d01f02100000200400600800a00c00e01001201401601801a01c01e020880 (by decide +kernel) r_17_17_16

theorem done_17 : Complete 17 :=
  closeDocket 17 [(1,0,17),(17,0,1),(17,1,1),(17,2,1),(17,3,1),(17,4,1),(17,5,1),(17,6,1),(17,7,1),(17,8,1),(17,9,1),(17,10,1),(17,11,1),(17,12,1),(17,13,1),(17,14,1),(17,15,1),(17,16,1)] (by decide) (by decide +kernel)
    (     .more w_b_17_1_0 (
     .more w_b_17_17_0 (
     .more w_b_17_17_1 (
     .more w_b_17_17_2 (
     .more w_b_17_17_3 (
     .more w_b_17_17_4 (
     .more w_b_17_17_5 (
     .more w_b_17_17_6 (
     .more w_b_17_17_7 (
     .more w_b_17_17_8 (
     .more w_b_17_17_9 (
     .more w_b_17_17_10 (
     .more w_b_17_17_11 (
     .more w_b_17_17_12 (
     .more w_b_17_17_13 (
     .more w_b_17_17_14 (
     .more w_b_17_17_15 (
     .more w_b_17_17_16 (.nil)))))))))))))))))))

private theorem w_b_18_1_0 : Works 18 1 0 18 :=
  fromBoard b_18_1_0 1 0 18 0x36d31baba2589f71959340d287101033c2daa792179b61548f309183035cafb299a381d69751138b205080 (by decide +kernel) r_18_1_0

private theorem w_b_18_2_0 : Works 18 2 0 9 :=
  fromBoard b_18_2_0 2 0 9 0xbaa9606d644c1c1b6991f69540b1820288de6543ca140b2789d613389100ae685c5d23480c0 (by decide +kernel) r_18_2_0

private theorem w_b_18_2_1 : Works 18 2 1 9 :=
  fromBoard b_18_2_1 2 1 9 0xb6991f69540b18102b9a171748d2030288de6543ca14002a9606d644c1c2b2789d613389100 (by decide +kernel) r_18_2_1

private theorem w_b_18_3_0 : Works 18 3 0 6 :=
  fromBoard b_18_3_0 3 0 6 0x2c99f611281ae57974090ea91d58f20202371538702989b50d180a2169330502781948b100 (by decide +kernel) r_18_3_0

private theorem w_b_18_3_1 : Works 18 3 1 6 :=
  fromBoard b_18_3_1 3 1 6 0x2a91d58f20102885a4cc14099f6112830237153870009e06522c40257974090a989b50d180 (by decide +kernel) r_18_3_1

private theorem w_b_18_3_2 : Works 18 3 2 6 :=
  fromBoard b_18_3_2 3 2 6 0x2a91d58f2010267d844a0c0a2169330502371538700095e5d024202781948b12989b50d180 (by decide +kernel) r_18_3_2

private theorem w_b_18_6_0 : Works 18 6 0 3 :=
  fromBoard b_18_6_0 6 0 3 0xb204c1adf486a9e445a5d404a1c3c39db38201a3409993009582c09172808d62408952008541c0 (by decide +kernel) r_18_6_0

private theorem w_b_18_6_1 : Works 18 6 1 3 :=
  fromBoard b_18_6_1 6 1 3 0x9db38102560b02358902150701f48501d40301a3400245ca0225480204c601e44401c3c2999300 (by decide +kernel) r_18_6_1

private theorem w_b_18_6_2 : Works 18 6 2 3 :=
  fromBoard b_18_6_2 6 2 3 0xa1c3c10245ca0204c69db38202358901f48501a34002254801e44499930002150701d4039582c0 (by decide +kernel) r_18_6_2

private theorem w_b_18_6_3 : Works 18 6 3 3 :=
  fromBoard b_18_6_3 6 3 3 0xa5d401023589a1c3c30225489db38202150701a3400204c699930001f4859582c001e444917280 (by decide +kernel) r_18_6_3

private theorem w_b_18_6_4 : Works 18 6 4 3 :=
  fromBoard b_18_6_4 6 4 3 0xa1c3c10204c60245ca9db38201f48502358901a34001e44402254899930001d4030215079582c0 (by decide +kernel) r_18_6_4

private theorem w_b_18_6_5 : Works 18 6 5 3 :=
  fromBoard b_18_6_5 6 5 3 0x9db38101d40301f48502150702358902560b01a34001c3c201e4440204c60225480245ca999300 (by decide +kernel) r_18_6_5

private theorem w_b_18_9_0 : Works 18 9 0 2 :=
  fromBoard b_18_9_0 9 0 2 0x2e701b5b26c688ad91ea606a571685849d50e650201302548091102340088f02138080d01f30078b01d280 (by decide +kernel) r_18_9_0

private theorem w_b_18_9_1 : Works 18 9 1 2 :=
  fromBoard b_18_9_1 9 1 2 0x2650102444088f02034078b01c2406870181405830130008d00213807cc01d2806c80191805c40150a5480 (by decide +kernel) r_18_9_1

private theorem w_b_18_9_2 : Works 18 9 2 2 :=
  fromBoard b_18_9_2 9 2 2 0x265010223c078b01a1c058302444080d01c24060501300084e01d2806460150808d001f3006c8017125480 (by decide +kernel) r_18_9_2

private theorem w_b_18_9_3 : Works 18 9 3 2 :=
  fromBoard b_18_9_3 9 3 2 0x285810223c07099d50c084e01b2265020203406870130007cc0191a548001e2c060591100074a017123400 (by decide +kernel) r_18_9_3

private theorem w_b_18_9_4 : Works 18 9 4 2 :=
  fromBoard b_18_9_4 9 4 2 0x2650101e2c05830203406050223c068702444070901300074a0150807cc01710084e0191808d001b225480 (by decide +kernel) r_18_9_4

private theorem w_b_18_9_5 : Works 18 9 5 2 :=
  fromBoard b_18_9_5 9 5 2 0x2650101c24091101a1c088f01814080d0160c078b0130006c80234006460213805c401f30054201d2a5480 (by decide +kernel) r_18_9_5

private theorem w_b_18_9_6 : Works 18 9 6 2 :=
  fromBoard b_18_9_6 9 6 2 0x2858101c24088f9d50c06c80213a650201a1c080d01300064601f32548001814078b9110005c401d2a3400 (by decide +kernel) r_18_9_6

private theorem w_b_18_9_7 : Works 18 9 7 2 :=
  fromBoard b_18_9_7 9 7 2 0x265010181407090203409110160c068701e2c088f0130005c401b2007cc02340054201918074a0213a5480 (by decide +kernel) r_18_9_7

private theorem w_b_18_9_8 : Works 18 9 8 2 :=
  fromBoard b_18_9_8 9 8 2 0x265010160c060501a1c070901e2c080d0223c091101300054201710064601b20074a01f30084e023425480 (by decide +kernel) r_18_9_8

private theorem w_b_18_18_0 : Works 18 18 0 1 :=
  fromBoard b_18_18_0 18 0 1 0xd81d52d11cd0c8fc4ec0dbccb8bb4ab09ac8a87a46a059c49839420009008c08808408007c07807407006c06806406005c05805405004c0 (by decide +kernel) r_18_18_0

private theorem w_b_18_18_1 : Works 18 18 1 1 :=
  fromBoard b_18_18_1 18 1 1 0x94102302101f01d01b01901701501301100f00d00b00900700500300002202001e01c01a01801601401201000e00c00a008006004002900 (by decide +kernel) r_18_18_1

private theorem w_b_18_18_2 : Works 18 18 2 1 :=
  fromBoard b_18_18_2 18 2 1 0x98102201e01a01601200e00a00694202101d01901501100d00900500002001c01801401000c00800490001f01b01701300f00b0070038c0 (by decide +kernel) r_18_18_2

private theorem w_b_18_18_3 : Works 18 18 3 1 :=
  fromBoard b_18_18_3 18 3 1 0x9c102101b01500f00998302001a01400e00894201f01901300d00700001e01801200c00690001d01701100b0058c001c01601000a004880 (by decide +kernel) r_18_18_3

private theorem w_b_18_18_4 : Works 18 18 4 1 :=
  fromBoard b_18_18_4 18 4 1 0x98101e01600e00602201a01200a94201d01500d00502101901100900001c01400c00402001801000890001b01300b00301f01700f0078c0 (by decide +kernel) r_18_18_4

private theorem w_b_18_18_5 : Works 18 18 5 1 :=
  fromBoard b_18_18_5 18 5 1 0x94101b01100702101700d00301d01300902301900f00501f01500b00001a01000602001600c00201c01200802201800e00401e01400a900 (by decide +kernel) r_18_18_5

private theorem w_b_18_18_6 : Works 18 18 6 1 :=
  fromBoard b_18_18_6 18 6 1 0xa8101e012a4601d011a0501c0109c401b00f98301a00e94201900d00001800c90001700b8c001600a8800150098400140088000130077c0 (by decide +kernel) r_18_18_6

private theorem w_b_18_18_7 : Works 18 18 7 1 :=
  fromBoard b_18_18_7 18 7 1 0x94101700901f01100301900b02101300501b00d02301500701d00f00001600801e01000201800a02001200401a00c02201400601c00e900 (by decide +kernel) r_18_18_7

private theorem w_b_18_18_8 : Works 18 18 8 1 :=
  fromBoard b_18_18_8 18 8 1 0x98101600601a00a01e00e02201294201500501900901d00d02101100001400401800801c00c02001090001300301700701b00b01f00f8c0 (by decide +kernel) r_18_18_8

private theorem w_b_18_18_9 : Works 18 18 9 1 :=
  fromBoard b_18_18_9 18 9 1 0xb4101bb0901aac8019a87018a46017a050169c40159830149420130000129000118c001088000f84000e80000d7c000c78000b74000a700 (by decide +kernel) r_18_18_9

private theorem w_b_18_18_10 : Works 18 18 10 1 :=
  fromBoard b_18_18_10 18 10 1 0x98101202200e01e00a01a00601694201102100d01d00901900501500001002000c01c00801800401490000f01f00b01b0070170030138c0 (by decide +kernel) r_18_18_10

private theorem w_b_18_18_11 : Works 18 18 11 1 :=
  fromBoard b_18_18_11 18 11 1 0x94100f01d00701502300d01b00501302100b01900301101f00901700000e01c00601402200c01a00401202000a01800201001e008016900 (by decide +kernel) r_18_18_11

private theorem w_b_18_18_12 : Works 18 18 12 1 :=
  fromBoard b_18_18_12 18 12 1 0xa8101201ea4601101da0501001c9c400f01b98300e01a94200d01900000c01890000b0178c000a0168800090158400080148000070137c0 (by decide +kernel) r_18_18_12

private theorem w_b_18_18_13 : Works 18 18 13 1 :=
  fromBoard b_18_18_13 18 13 1 0x94100b01501f00500f01902300901301d00300d01702100701101b00000a01401e00400e01802200801201c00200c01602000601001a900 (by decide +kernel) r_18_18_13

private theorem w_b_18_18_14 : Works 18 18 14 1 :=
  fromBoard b_18_18_14 18 14 1 0x98100a01201a02200600e01601e94200901101902100500d01501d00000801001802000400c01401c90000700f01701f00300b01301b8c0 (by decide +kernel) r_18_18_14

private theorem w_b_18_18_15 : Works 18 18 15 1 :=
  fromBoard b_18_18_15 18 15 1 0x9c100900f01501b02198300800e01401a02094200700d01301901f00000600c01201801e90000500b01101701d8c000400a01001601c880 (by decide +kernel) r_18_18_15

private theorem w_b_18_18_16 : Works 18 18 16 1 :=
  fromBoard b_18_18_16 18 16 1 0x98100600a00e01201601a01e02294200500900d01101501901d02100000400800c01001401801c02090000300700b00f01301701b01f8c0 (by decide +kernel) r_18_18_16

private theorem w_b_18_18_17 : Works 18 18 17 1 :=
  fromBoard b_18_18_17 18 17 1 0x94100300500700900b00d00f01101301501701901b01d01f02102300000200400600800a00c00e01001201401601801a01c01e020022900 (by decide +kernel) r_18_18_17

theorem done_18 : Complete 18 :=
  closeDocket 18 [(1,0,18),(2,0,9),(2,1,9),(3,0,6),(3,1,6),(3,2,6),(6,0,3),(6,1,3),(6,2,3),(6,3,3),(6,4,3),(6,5,3),(9,0,2),(9,1,2),(9,2,2),(9,3,2),(9,4,2),(9,5,2),(9,6,2),(9,7,2),(9,8,2),(18,0,1),(18,1,1),(18,2,1),(18,3,1),(18,4,1),(18,5,1),(18,6,1),(18,7,1),(18,8,1),(18,9,1),(18,10,1),(18,11,1),(18,12,1),(18,13,1),(18,14,1),(18,15,1),(18,16,1),(18,17,1)] (by decide) (by decide +kernel)
    (     .more w_b_18_1_0 (
     .more w_b_18_2_0 (
     .more w_b_18_2_1 (
     .more w_b_18_3_0 (
     .more w_b_18_3_1 (
     .more w_b_18_3_2 (
     .more w_b_18_6_0 (
     .more w_b_18_6_1 (
     .more w_b_18_6_2 (
     .more w_b_18_6_3 (
     .more w_b_18_6_4 (
     .more w_b_18_6_5 (
     .more w_b_18_9_0 (
     .more w_b_18_9_1 (
     .more w_b_18_9_2 (
     .more w_b_18_9_3 (
     .more w_b_18_9_4 (
     .more w_b_18_9_5 (
     .more w_b_18_9_6 (
     .more w_b_18_9_7 (
     .more w_b_18_9_8 (
     .more w_b_18_18_0 (
     .more w_b_18_18_1 (
     .more w_b_18_18_2 (
     .more w_b_18_18_3 (
     .more w_b_18_18_4 (
     .more w_b_18_18_5 (
     .more w_b_18_18_6 (
     .more w_b_18_18_7 (
     .more w_b_18_18_8 (
     .more w_b_18_18_9 (
     .more w_b_18_18_10 (
     .more w_b_18_18_11 (
     .more w_b_18_18_12 (
     .more w_b_18_18_13 (
     .more w_b_18_18_14 (
     .more w_b_18_18_15 (
     .more w_b_18_18_16 (
     .more w_b_18_18_17 (.nil))))))))))))))))))))))))))))))))))))))))

private theorem w_b_19_1_0 : Works 19 1 0 19 :=
  fromBoard b_19_1_0 1 0 19 0xe77d31baba2589f71959340d287101036cf0b6a9e485e6d85523cc2460c0e35cafb299a381d69751138b205080 (by decide +kernel) r_19_1_0

private theorem w_b_19_19_0 : Works 19 19 0 1 :=
  fromBoard b_19_19_0 19 0 1 0xe41e13dd2d91d50d0fccec8dc4cc0bbcab89b48b07ac6a85a44a039c20009809409008c08808408007c07807407006c06806406005c0580540500 (by decide +kernel) r_19_19_0

private theorem w_b_19_19_1 : Works 19 19 1 1 :=
  fromBoard b_19_19_1 19 1 1 0x9c102502302101f01d01b01901701501301100f00d00b00900700500300002402202001e01c01a01801601401201000e00c00a008006004002980 (by decide +kernel) r_19_19_1

private theorem w_b_19_19_2 : Works 19 19 2 1 :=
  fromBoard b_19_19_2 19 2 1 0x9c102301f01b01701300f00b00700302502101d01901501100d00900500002201e01a01601200e00a00600202402001c01801401000c008004980 (by decide +kernel) r_19_19_2

private theorem w_b_19_19_3 : Works 19 19 3 1 :=
  fromBoard b_19_19_3 19 3 1 0x9c102101b01500f00900302301d01701100b00502501f01901300d00700002001a01400e00800202201c01601000a00402401e01801200c006980 (by decide +kernel) r_19_19_3

private theorem w_b_19_19_4 : Works 19 19 4 1 :=
  fromBoard b_19_19_4 19 4 1 0x9c101f01700f00702501d01500d00502301b01300b00302101901100900001e01600e00602401c01400c00402201a01200a002020018010008980 (by decide +kernel) r_19_19_4

private theorem w_b_19_19_5 : Works 19 19 5 1 :=
  fromBoard b_19_19_5 19 5 1 0x9c101d01300902501b01100702301900f00502101700d00301f01500b00001c01200802401a01000602201800e00402001600c00201e01400a980 (by decide +kernel) r_19_19_5

private theorem w_b_19_19_6 : Works 19 19 6 1 :=
  fromBoard b_19_19_6 19 6 1 0x9c101b00f00301d01100501f01300702101500902301700b02501900d00001a00e00201c01000401e01200602001400802201600a02401800c980 (by decide +kernel) r_19_19_6

private theorem w_b_19_19_7 : Works 19 19 7 1 :=
  fromBoard b_19_19_7 19 7 1 0x9c101900b02301500701f01100301b00d02501700902101300501d00f00001800a02201400601e01000201a00c02401600802001200401c00e980 (by decide +kernel) r_19_19_7

private theorem w_b_19_19_8 : Works 19 19 8 1 :=
  fromBoard b_19_19_8 19 8 1 0x9c101700701d00d02301300301900901f00f02501500501b00b02101100001600601c00c02201200201800801e00e02401400401a00a020010980 (by decide +kernel) r_19_19_8

private theorem w_b_19_19_9 : Works 19 19 9 1 :=
  fromBoard b_19_19_9 19 9 1 0x9c101500301700501900701b00901d00b01f00d02100f02301102501300001400201600401800601a00801c00a01e00c02000e022010024012980 (by decide +kernel) r_19_19_9

private theorem w_b_19_19_10 : Works 19 19 10 1 :=
  fromBoard b_19_19_10 19 10 1 0x9c101302501102300f02100d01f00b01d00901b00701900501700301500001202401002200e02000c01e00a01c00801a006018004016002014980 (by decide +kernel) r_19_19_10

private theorem w_b_19_19_11 : Works 19 19 11 1 :=
  fromBoard b_19_19_11 19 11 1 0x9c101102100b01b00501502500f01f00901900301302300d01d00701700001002000a01a00401402400e01e00801800201202200c01c006016980 (by decide +kernel) r_19_19_11

private theorem w_b_19_19_12 : Works 19 19 12 1 :=
  fromBoard b_19_19_12 19 12 1 0x9c100f01d00501302100901702500d01b00301101f00701502300b01900000e01c00401202000801602400c01a00201001e00601402200a018980 (by decide +kernel) r_19_19_12

private theorem w_b_19_19_13 : Works 19 19 13 1 :=
  fromBoard b_19_19_13 19 13 1 0x9c100d01902500b01702300901502100701301f00501101d00300f01b00000c01802400a01602200801402000601201e00401001c00200e01a980 (by decide +kernel) r_19_19_13

private theorem w_b_19_19_14 : Works 19 19 14 1 :=
  fromBoard b_19_19_14 19 14 1 0x9c100b01501f00300d01702100500f01902300701101b02500901301d00000a01401e00200c01602000400e01802200601001a02400801201c980 (by decide +kernel) r_19_19_14

private theorem w_b_19_19_15 : Works 19 19 15 1 :=
  fromBoard b_19_19_15 19 15 1 0x9c100901101902100300b01301b02300500d01501d02500700f01701f00000801001802000200a01201a02200400c01401c02400600e01601e980 (by decide +kernel) r_19_19_15

private theorem w_b_19_19_16 : Works 19 19 16 1 :=
  fromBoard b_19_19_16 19 16 1 0x9c100700d01301901f02500500b01101701d02300300900f01501b02100000600c01201801e02400400a01001601c02200200800e01401a020980 (by decide +kernel) r_19_19_16

private theorem w_b_19_19_17 : Works 19 19 17 1 :=
  fromBoard b_19_19_17 19 17 1 0x9c100500900d01101501901d02102500300700b00f01301701b01f02300000400800c01001401801c02002400200600a00e01201601a01e022980 (by decide +kernel) r_19_19_17

private theorem w_b_19_19_18 : Works 19 19 18 1 :=
  fromBoard b_19_19_18 19 18 1 0x9c100300500700900b00d00f01101301501701901b01d01f02102302500000200400600800a00c00e01001201401601801a01c01e020022024980 (by decide +kernel) r_19_19_18

theorem done_19 : Complete 19 :=
  closeDocket 19 [(1,0,19),(19,0,1),(19,1,1),(19,2,1),(19,3,1),(19,4,1),(19,5,1),(19,6,1),(19,7,1),(19,8,1),(19,9,1),(19,10,1),(19,11,1),(19,12,1),(19,13,1),(19,14,1),(19,15,1),(19,16,1),(19,17,1),(19,18,1)] (by decide) (by decide +kernel)
    (     .more w_b_19_1_0 (
     .more w_b_19_19_0 (
     .more w_b_19_19_1 (
     .more w_b_19_19_2 (
     .more w_b_19_19_3 (
     .more w_b_19_19_4 (
     .more w_b_19_19_5 (
     .more w_b_19_19_6 (
     .more w_b_19_19_7 (
     .more w_b_19_19_8 (
     .more w_b_19_19_9 (
     .more w_b_19_19_10 (
     .more w_b_19_19_11 (
     .more w_b_19_19_12 (
     .more w_b_19_19_13 (
     .more w_b_19_19_14 (
     .more w_b_19_19_15 (
     .more w_b_19_19_16 (
     .more w_b_19_19_17 (
     .more w_b_19_19_18 (.nil)))))))))))))))))))))
end Gale

namespace Gale
theorem complete {D : ℕ} (lo : 0 < D) (hi : D ≤ 19) : Complete D := by
  have cases : D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 ∨ D = 11 ∨ D = 12 ∨ D = 13 ∨ D = 14 ∨ D = 15 ∨ D = 16 ∨ D = 17 ∨ D = 18 ∨ D = 19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done_1
  · exact done_2
  · exact done_3
  · exact done_4
  · exact done_5
  · exact done_6
  · exact done_7
  · exact done_8
  · exact done_9
  · exact done_10
  · exact done_11
  · exact done_12
  · exact done_13
  · exact done_14
  · exact done_15
  · exact done_16
  · exact done_17
  · exact done_18
  · exact done_19
#print axioms complete
end Gale
