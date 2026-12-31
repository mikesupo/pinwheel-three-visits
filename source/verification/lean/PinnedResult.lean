import Pin8_000
import Pin8_001
import Pin8_002
import Pin8_003
import Pin8_004
import Pin8_005
import Pin8_006
import Pin8_007
import Pin8_008
import Pin8_009
import Pin8_010
import Pin8_011
import Pin8_012
import Pin8_013
import Pin8_014
import Pin8_015
import Pin8_016
import Pin8_017
import Pin8_018
import Pin8_019
import Pin8_020
import Pin8_021
import Pin8_022
import Pin8_023
import Pin8_024
import Pin8_025
import Pin8_026
import Pin8_027
import Pin8_028
import Pin8_029
import Pin8_030
import Pin8_031
import Pin8_032
import Pin8_033
import Pin8_034
import Pin8_035
import Pin8_036
import Pin8_037
import Pin8_038
import Pin8_039
import Pin8_040
import Pin8_041
import Pin8_042
import Pin8_043
import Pin8_044
import Pin8_045
import Pin8_046
import Pin8_047
import Pin8_048
import Pin8_049
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
theorem tailLength : tails8.length = 5040 := by decide +kernel
theorem pinnedVerified : PinnedFact := by
  have h0 := Pin8_000
  have h1 := h0.join Pin8_001 (by omega) (by omega)
  have h2 := h1.join Pin8_002 (by omega) (by omega)
  have h3 := h2.join Pin8_003 (by omega) (by omega)
  have h4 := h3.join Pin8_004 (by omega) (by omega)
  have h5 := h4.join Pin8_005 (by omega) (by omega)
  have h6 := h5.join Pin8_006 (by omega) (by omega)
  have h7 := h6.join Pin8_007 (by omega) (by omega)
  have h8 := h7.join Pin8_008 (by omega) (by omega)
  have h9 := h8.join Pin8_009 (by omega) (by omega)
  have h10 := h9.join Pin8_010 (by omega) (by omega)
  have h11 := h10.join Pin8_011 (by omega) (by omega)
  have h12 := h11.join Pin8_012 (by omega) (by omega)
  have h13 := h12.join Pin8_013 (by omega) (by omega)
  have h14 := h13.join Pin8_014 (by omega) (by omega)
  have h15 := h14.join Pin8_015 (by omega) (by omega)
  have h16 := h15.join Pin8_016 (by omega) (by omega)
  have h17 := h16.join Pin8_017 (by omega) (by omega)
  have h18 := h17.join Pin8_018 (by omega) (by omega)
  have h19 := h18.join Pin8_019 (by omega) (by omega)
  have h20 := h19.join Pin8_020 (by omega) (by omega)
  have h21 := h20.join Pin8_021 (by omega) (by omega)
  have h22 := h21.join Pin8_022 (by omega) (by omega)
  have h23 := h22.join Pin8_023 (by omega) (by omega)
  have h24 := h23.join Pin8_024 (by omega) (by omega)
  have h25 := h24.join Pin8_025 (by omega) (by omega)
  have h26 := h25.join Pin8_026 (by omega) (by omega)
  have h27 := h26.join Pin8_027 (by omega) (by omega)
  have h28 := h27.join Pin8_028 (by omega) (by omega)
  have h29 := h28.join Pin8_029 (by omega) (by omega)
  have h30 := h29.join Pin8_030 (by omega) (by omega)
  have h31 := h30.join Pin8_031 (by omega) (by omega)
  have h32 := h31.join Pin8_032 (by omega) (by omega)
  have h33 := h32.join Pin8_033 (by omega) (by omega)
  have h34 := h33.join Pin8_034 (by omega) (by omega)
  have h35 := h34.join Pin8_035 (by omega) (by omega)
  have h36 := h35.join Pin8_036 (by omega) (by omega)
  have h37 := h36.join Pin8_037 (by omega) (by omega)
  have h38 := h37.join Pin8_038 (by omega) (by omega)
  have h39 := h38.join Pin8_039 (by omega) (by omega)
  have h40 := h39.join Pin8_040 (by omega) (by omega)
  have h41 := h40.join Pin8_041 (by omega) (by omega)
  have h42 := h41.join Pin8_042 (by omega) (by omega)
  have h43 := h42.join Pin8_043 (by omega) (by omega)
  have h44 := h43.join Pin8_044 (by omega) (by omega)
  have h45 := h44.join Pin8_045 (by omega) (by omega)
  have h46 := h45.join Pin8_046 (by omega) (by omega)
  have h47 := h46.join Pin8_047 (by omega) (by omega)
  have h48 := h47.join Pin8_048 (by omega) (by omega)
  have h49 := h48.join Pin8_049 (by omega) (by omega)
  exact h49.finish tailLength
#print axioms pinnedVerified
end Three
