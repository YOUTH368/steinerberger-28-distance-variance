/- SPDX-License-Identifier: MIT -/
import OddMiddleMath

set_option warningAsError true
set_option maxRecDepth 15000
set_option maxHeartbeats 0
namespace MiddleZ.Odd
open Set

def lowP5 : List Int := [-3410, 0, 67410, 0, -72000, 333480, -1272000, 1142370, 0, -254150, -145530, 1478400, -2349270, 1282950, -85800, -595590, 1031400, -827460, 285100, 0, -15900]
def lowZ5 : List Int := [-3410, -13640, 33310, 201440, 482750, 1202720, 1414830, 1314930, 1098870, 708350, -60460, 67010, 16060, -5060, 126100, -63600, -15900]
theorem lowFactor5 : lowP5 = factor4 lowZ5 := by decide +kernel
theorem lowNorm5 : exactOddRow 5 (sc 500 lowP5) 43659 := by decide +kernel
theorem lowSign5 : ∃ xs : List Int, signRadix lowZ5 xs 5 = true := by radix_cert lowZ5 0 1 1
theorem lowEndpoints5 : (ratEvalZ lowZ5 22931977 100000000).1 < 0 ∧ 0 < (ratEvalZ lowZ5 22931978 100000000).1 := by decide +kernel
theorem lowRoot5 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 5) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 5) t = 0 →
      t ∈ Ioo (22931977/100000000) (22931978/100000000) := by
  exact exactScalar_root 5 lowP5 lowZ5 43659 (22931977:Int) (22931978:Int) 5
    (by decide) (by decide) (by decide) (by decide)
    lowFactor5 lowNorm5 (signRadix_sound _ _ lowSign5).1 (signRadix_sound _ _ lowSign5).2 lowEndpoints5.1 lowEndpoints5.2
#print axioms lowFactor5
#print axioms lowNorm5
#print axioms lowSign5
#print axioms lowEndpoints5
#print axioms lowRoot5
def lowP7 : List Int := [-3008432, 0, 13501488, 0, -12556544, 0, 2283008, 58309251, -196909440, 168920752, 0, -40271140, 0, 12514992, -30918888, 214359418, -353849496, 201495840, -12388376, -29742804, 4764760, -56915040, 149552312, -135291429, 50373960, 0, -4575816, 0, 351624]
def lowZ7 : List Int := [-3008432, -12033728, -16582832, -6162688, 17163216, 51331392, 96561360, 211381891, 257412316, 265192718, 265263180, 247892645, 203350056, 134419348, 12965568, 25213181, 3537156, -18191698, -18490948, -5620965, 16922640, -11270784, -1059576, 1406496, 351624]
theorem lowFactor7 : lowP7 = factor4 lowZ7 := by decide +kernel
theorem lowNorm7 : exactOddRow 7 (sc 500 lowP7) 4416984 := by decide +kernel
theorem lowSign7 : ∃ xs : List Int, signRadix lowZ7 xs 16 = true := by radix_cert lowZ7 0 1 1
theorem lowEndpoints7 : (ratEvalZ lowZ7 55668440 100000000).1 < 0 ∧ 0 < (ratEvalZ lowZ7 55668441 100000000).1 := by decide +kernel
theorem lowRoot7 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 7) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 7) t = 0 →
      t ∈ Ioo (55668440/100000000) (55668441/100000000) := by
  exact exactScalar_root 7 lowP7 lowZ7 4416984 (55668440:Int) (55668441:Int) 16
    (by decide) (by decide) (by decide) (by decide)
    lowFactor7 lowNorm7 (signRadix_sound _ _ lowSign7).1 (signRadix_sound _ _ lowSign7).2 lowEndpoints7.1 lowEndpoints7.2
#print axioms lowFactor7
#print axioms lowNorm7
#print axioms lowSign7
#print axioms lowEndpoints7
#print axioms lowRoot7
def lowP9 : List Int := [-3696266394, 0, 12987155610, 0, -11548293120, 0, 2664990720, 0, -444165120, 53092981656, -168516246528, 142121468970, 0, -35564729130, 0, 11857358016, 0, -3738990780, -30317073930, 188068302576, -300414641670, 173054943180, -9713798640, -28403654400, 4533106032, 6038026578, -1472453640, -51468837390, 127351624680, -117951219612, 46147984848, 0, -5325685200, 0, 710356068, 0, -52243380]
def lowZ9 : List Int := [-3696266394, -14785065576, -23975508330, -21976705440, -11046060810, 6559021656, 31246128774, 63422847360, 103052599110, 203191787376, 248380568982, 265280569722, 280553415390, 285296002650, 270605228166, 239435346618, 194740612686, 135736290270, 31320569340, 38459942442, 13706260452, -13333682574, -22766891220, -23104024470, -18322635276, -6362250012, 13365151308, -10021248720, -50642820, 1796556672, 187922268, -208973520, -52243380]
theorem lowFactor9 : lowP9 = factor4 lowZ9 := by decide +kernel
theorem lowNorm9 : exactOddRow 9 (sc 500 lowP9) 2807136475 := by decide +kernel
theorem lowSign9 : ∃ xs : List Int, signRadix lowZ9 xs 24 = true := by radix_cert lowZ9 0 1 1
theorem lowEndpoints9 : (ratEvalZ lowZ9 67609820 100000000).1 < 0 ∧ 0 < (ratEvalZ lowZ9 67609821 100000000).1 := by decide +kernel
theorem lowRoot9 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 9) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 9) t = 0 →
      t ∈ Ioo (67609820/100000000) (67609821/100000000) := by
  exact exactScalar_root 9 lowP9 lowZ9 2807136475 (67609820:Int) (67609821:Int) 24
    (by decide) (by decide) (by decide) (by decide)
    lowFactor9 lowNorm9 (signRadix_sound _ _ lowSign9).1 (signRadix_sound _ _ lowSign9).2 lowEndpoints9.1 lowEndpoints9.2
#print axioms lowFactor9
#print axioms lowNorm9
#print axioms lowSign9
#print axioms lowEndpoints9
#print axioms lowRoot9
def lowP11 : List Int := [-14372499372, 0, 45439444908, 0, -39620782080, 0, 10565541888, 0, -2330634240, 0, 343461888, 180308322623, -552703776768, 461229468876, 0, -119628138542, 0, 41934550856, 0, -14705625495, 0, 4435995520, -107059081272, 613741959116, -980002359336, 570743523504, -29034760700, -100405075331, 15371343900, 24864541680, -6076624840, -5152390782, 1761861640, -159868955532, 411686730312, -392139688941, 158539867640, 0, -21137910596, 0, 3729681252, 0, -490703884, 0, 32712108]
def lowZ11 : List Int := [-14372499372, -57489997488, -98285548812, -105692207808, -88263811020, -54554194992, -2551654380, 69755516160, 162048387732, 274008031440, 405658980276, 737334089855, 896662439024, 972502575506, 1053713047024, 1109524262759, 1109166631892, 1063805114460, 984604670500, 868024634554, 710524341164, 512999120392, 169285221028, 186960850978, 93601858812, -12472383396, -61977264272, -86033247773, -100389453956, -95930461198, -69617472716, -23564082509, 41877977064, -33511981888, 1732083056, 6936525376, -32433808, -1308573376, -163582804, 130848432, 32712108]
theorem lowFactor11 : lowP11 = factor4 lowZ11 := by decide +kernel
theorem lowNorm11 : exactOddRow 11 (sc 500 lowP11) 7299482814 := by decide +kernel
theorem lowSign11 : ∃ xs : List Int, signRadix lowZ11 xs 32 = true := by radix_cert lowZ11 0 1 1
theorem lowEndpoints11 : (ratEvalZ lowZ11 74308223 100000000).1 < 0 ∧ 0 < (ratEvalZ lowZ11 74308224 100000000).1 := by decide +kernel
theorem lowRoot11 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 11) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 11) t = 0 →
      t ∈ Ioo (74308223/100000000) (74308224/100000000) := by
  exact exactScalar_root 11 lowP11 lowZ11 7299482814 (74308223:Int) (74308224:Int) 32
    (by decide) (by decide) (by decide) (by decide)
    lowFactor11 lowNorm11 (signRadix_sound _ _ lowSign11).1 (signRadix_sound _ _ lowSign11).2 lowEndpoints11.1 lowEndpoints11.2
#print axioms lowFactor11
#print axioms lowNorm11
#print axioms lowSign11
#print axioms lowEndpoints11
#print axioms lowRoot11
end MiddleZ.Odd
