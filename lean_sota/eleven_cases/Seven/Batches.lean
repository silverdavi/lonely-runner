import Seven.Finite

/-! Exhaust the 65 groups of sixteen rows. The split bounds peak memory. -/
namespace Eleven.Seven
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem b0 : batch 0=true := by decide +kernel
private theorem b1 : batch 1=true := by decide +kernel
private theorem b2 : batch 2=true := by decide +kernel
private theorem b3 : batch 3=true := by decide +kernel
private theorem b4 : batch 4=true := by decide +kernel
private theorem b5 : batch 5=true := by decide +kernel
private theorem b6 : batch 6=true := by decide +kernel
private theorem b7 : batch 7=true := by decide +kernel
private theorem b8 : batch 8=true := by decide +kernel
private theorem b9 : batch 9=true := by decide +kernel
private theorem b10 : batch 10=true := by decide +kernel
private theorem b11 : batch 11=true := by decide +kernel
private theorem b12 : batch 12=true := by decide +kernel
private theorem b13 : batch 13=true := by decide +kernel
private theorem b14 : batch 14=true := by decide +kernel
private theorem b15 : batch 15=true := by decide +kernel
private theorem b16 : batch 16=true := by decide +kernel
private theorem b17 : batch 17=true := by decide +kernel
private theorem b18 : batch 18=true := by decide +kernel
private theorem b19 : batch 19=true := by decide +kernel
private theorem b20 : batch 20=true := by decide +kernel
private theorem b21 : batch 21=true := by decide +kernel
private theorem b22 : batch 22=true := by decide +kernel
private theorem b23 : batch 23=true := by decide +kernel
private theorem b24 : batch 24=true := by decide +kernel
private theorem b25 : batch 25=true := by decide +kernel
private theorem b26 : batch 26=true := by decide +kernel
private theorem b27 : batch 27=true := by decide +kernel
private theorem b28 : batch 28=true := by decide +kernel
private theorem b29 : batch 29=true := by decide +kernel
private theorem b30 : batch 30=true := by decide +kernel
private theorem b31 : batch 31=true := by decide +kernel
private theorem b32 : batch 32=true := by decide +kernel
private theorem b33 : batch 33=true := by decide +kernel
private theorem b34 : batch 34=true := by decide +kernel
private theorem b35 : batch 35=true := by decide +kernel
private theorem b36 : batch 36=true := by decide +kernel
private theorem b37 : batch 37=true := by decide +kernel
private theorem b38 : batch 38=true := by decide +kernel
private theorem b39 : batch 39=true := by decide +kernel
private theorem b40 : batch 40=true := by decide +kernel
private theorem b41 : batch 41=true := by decide +kernel
private theorem b42 : batch 42=true := by decide +kernel
private theorem b43 : batch 43=true := by decide +kernel
private theorem b44 : batch 44=true := by decide +kernel
private theorem b45 : batch 45=true := by decide +kernel
private theorem b46 : batch 46=true := by decide +kernel
private theorem b47 : batch 47=true := by decide +kernel
private theorem b48 : batch 48=true := by decide +kernel
private theorem b49 : batch 49=true := by decide +kernel
private theorem b50 : batch 50=true := by decide +kernel
private theorem b51 : batch 51=true := by decide +kernel
private theorem b52 : batch 52=true := by decide +kernel
private theorem b53 : batch 53=true := by decide +kernel
private theorem b54 : batch 54=true := by decide +kernel
private theorem b55 : batch 55=true := by decide +kernel
private theorem b56 : batch 56=true := by decide +kernel
private theorem b57 : batch 57=true := by decide +kernel
private theorem b58 : batch 58=true := by decide +kernel
private theorem b59 : batch 59=true := by decide +kernel
private theorem b60 : batch 60=true := by decide +kernel
private theorem b61 : batch 61=true := by decide +kernel
private theorem b62 : batch 62=true := by decide +kernel
private theorem b63 : batch 63=true := by decide +kernel
private theorem b64 : batch 64=true := by decide +kernel

theorem batches : (List.range 65).all batch=true := by
  have exp : List.range 65 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] := by decide +kernel
  rw [exp]
  simp only [List.all_cons,List.all_nil,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64]
  rfl

end Eleven.Seven
