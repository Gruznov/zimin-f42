import Zimin.F42.Lower.Threshold
import Zimin.F42.Lower.Certificates.P00
import Zimin.F42.Lower.Certificates.P01
import Zimin.F42.Lower.Certificates.P02
import Zimin.F42.Lower.Certificates.P03
import Zimin.F42.Lower.Certificates.P04
import Zimin.F42.Lower.Certificates.P05
import Zimin.F42.Lower.Certificates.P06
import Zimin.F42.Lower.Certificates.P07
import Zimin.F42.Lower.Certificates.P08
import Zimin.F42.Lower.Certificates.P09
import Zimin.F42.Lower.Certificates.P10
import Zimin.F42.Lower.Certificates.P11
import Zimin.F42.Lower.Certificates.P12
import Zimin.F42.Lower.Certificates.P13
import Zimin.F42.Lower.Certificates.P14
import Zimin.F42.Lower.Certificates.P15
import Zimin.F42.Lower.Certificates.P16
import Zimin.F42.Lower.Certificates.P17
import Zimin.F42.Lower.Certificates.P18

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

def suffixEnd : Word := []

private theorem boundEnd : Bounds anchor 18614 suffixEnd := bounds_empty _ _

def suffix72 : Word := c72 ++ suffixEnd

private theorem bound72 : Bounds anchor 18432 suffix72 :=
  bounds_append (n := 182) (chunk := c72) (suffix := suffixEnd) rfl rfl checked72 boundEnd

def suffix71 : Word := c71 ++ suffix72

private theorem bound71 : Bounds anchor 18176 suffix71 :=
  bounds_append (n := 256) (chunk := c71) (suffix := suffix72) rfl rfl checked71 bound72

def suffix70 : Word := c70 ++ suffix71

private theorem bound70 : Bounds anchor 17920 suffix70 :=
  bounds_append (n := 256) (chunk := c70) (suffix := suffix71) rfl rfl checked70 bound71

def suffix69 : Word := c69 ++ suffix70

private theorem bound69 : Bounds anchor 17664 suffix69 :=
  bounds_append (n := 256) (chunk := c69) (suffix := suffix70) rfl rfl checked69 bound70

def suffix68 : Word := c68 ++ suffix69

private theorem bound68 : Bounds anchor 17408 suffix68 :=
  bounds_append (n := 256) (chunk := c68) (suffix := suffix69) rfl rfl checked68 bound69

def suffix67 : Word := c67 ++ suffix68

private theorem bound67 : Bounds anchor 17152 suffix67 :=
  bounds_append (n := 256) (chunk := c67) (suffix := suffix68) rfl rfl checked67 bound68

def suffix66 : Word := c66 ++ suffix67

private theorem bound66 : Bounds anchor 16896 suffix66 :=
  bounds_append (n := 256) (chunk := c66) (suffix := suffix67) rfl rfl checked66 bound67

def suffix65 : Word := c65 ++ suffix66

private theorem bound65 : Bounds anchor 16640 suffix65 :=
  bounds_append (n := 256) (chunk := c65) (suffix := suffix66) rfl rfl checked65 bound66

def suffix64 : Word := c64 ++ suffix65

private theorem bound64 : Bounds anchor 16384 suffix64 :=
  bounds_append (n := 256) (chunk := c64) (suffix := suffix65) rfl rfl checked64 bound65

def suffix63 : Word := c63 ++ suffix64

private theorem bound63 : Bounds anchor 16128 suffix63 :=
  bounds_append (n := 256) (chunk := c63) (suffix := suffix64) rfl rfl checked63 bound64

def suffix62 : Word := c62 ++ suffix63

private theorem bound62 : Bounds anchor 15872 suffix62 :=
  bounds_append (n := 256) (chunk := c62) (suffix := suffix63) rfl rfl checked62 bound63

def suffix61 : Word := c61 ++ suffix62

private theorem bound61 : Bounds anchor 15616 suffix61 :=
  bounds_append (n := 256) (chunk := c61) (suffix := suffix62) rfl rfl checked61 bound62

def suffix60 : Word := c60 ++ suffix61

private theorem bound60 : Bounds anchor 15360 suffix60 :=
  bounds_append (n := 256) (chunk := c60) (suffix := suffix61) rfl rfl checked60 bound61

def suffix59 : Word := c59 ++ suffix60

private theorem bound59 : Bounds anchor 15104 suffix59 :=
  bounds_append (n := 256) (chunk := c59) (suffix := suffix60) rfl rfl checked59 bound60

def suffix58 : Word := c58 ++ suffix59

private theorem bound58 : Bounds anchor 14848 suffix58 :=
  bounds_append (n := 256) (chunk := c58) (suffix := suffix59) rfl rfl checked58 bound59

def suffix57 : Word := c57 ++ suffix58

private theorem bound57 : Bounds anchor 14592 suffix57 :=
  bounds_append (n := 256) (chunk := c57) (suffix := suffix58) rfl rfl checked57 bound58

def suffix56 : Word := c56 ++ suffix57

private theorem bound56 : Bounds anchor 14336 suffix56 :=
  bounds_append (n := 256) (chunk := c56) (suffix := suffix57) rfl rfl checked56 bound57

def suffix55 : Word := c55 ++ suffix56

private theorem bound55 : Bounds anchor 14080 suffix55 :=
  bounds_append (n := 256) (chunk := c55) (suffix := suffix56) rfl rfl checked55 bound56

def suffix54 : Word := c54 ++ suffix55

private theorem bound54 : Bounds anchor 13824 suffix54 :=
  bounds_append (n := 256) (chunk := c54) (suffix := suffix55) rfl rfl checked54 bound55

def suffix53 : Word := c53 ++ suffix54

private theorem bound53 : Bounds anchor 13568 suffix53 :=
  bounds_append (n := 256) (chunk := c53) (suffix := suffix54) rfl rfl checked53 bound54

def suffix52 : Word := c52 ++ suffix53

private theorem bound52 : Bounds anchor 13312 suffix52 :=
  bounds_append (n := 256) (chunk := c52) (suffix := suffix53) rfl rfl checked52 bound53

def suffix51 : Word := c51 ++ suffix52

private theorem bound51 : Bounds anchor 13056 suffix51 :=
  bounds_append (n := 256) (chunk := c51) (suffix := suffix52) rfl rfl checked51 bound52

def suffix50 : Word := c50 ++ suffix51

private theorem bound50 : Bounds anchor 12800 suffix50 :=
  bounds_append (n := 256) (chunk := c50) (suffix := suffix51) rfl rfl checked50 bound51

def suffix49 : Word := c49 ++ suffix50

private theorem bound49 : Bounds anchor 12544 suffix49 :=
  bounds_append (n := 256) (chunk := c49) (suffix := suffix50) rfl rfl checked49 bound50

def suffix48 : Word := c48 ++ suffix49

private theorem bound48 : Bounds anchor 12288 suffix48 :=
  bounds_append (n := 256) (chunk := c48) (suffix := suffix49) rfl rfl checked48 bound49

def suffix47 : Word := c47 ++ suffix48

private theorem bound47 : Bounds anchor 12032 suffix47 :=
  bounds_append (n := 256) (chunk := c47) (suffix := suffix48) rfl rfl checked47 bound48

def suffix46 : Word := c46 ++ suffix47

private theorem bound46 : Bounds anchor 11776 suffix46 :=
  bounds_append (n := 256) (chunk := c46) (suffix := suffix47) rfl rfl checked46 bound47

def suffix45 : Word := c45 ++ suffix46

private theorem bound45 : Bounds anchor 11520 suffix45 :=
  bounds_append (n := 256) (chunk := c45) (suffix := suffix46) rfl rfl checked45 bound46

def suffix44 : Word := c44 ++ suffix45

private theorem bound44 : Bounds anchor 11264 suffix44 :=
  bounds_append (n := 256) (chunk := c44) (suffix := suffix45) rfl rfl checked44 bound45

def suffix43 : Word := c43 ++ suffix44

private theorem bound43 : Bounds anchor 11008 suffix43 :=
  bounds_append (n := 256) (chunk := c43) (suffix := suffix44) rfl rfl checked43 bound44

def suffix42 : Word := c42 ++ suffix43

private theorem bound42 : Bounds anchor 10752 suffix42 :=
  bounds_append (n := 256) (chunk := c42) (suffix := suffix43) rfl rfl checked42 bound43

def suffix41 : Word := c41 ++ suffix42

private theorem bound41 : Bounds anchor 10496 suffix41 :=
  bounds_append (n := 256) (chunk := c41) (suffix := suffix42) rfl rfl checked41 bound42

def suffix40 : Word := c40 ++ suffix41

private theorem bound40 : Bounds anchor 10240 suffix40 :=
  bounds_append (n := 256) (chunk := c40) (suffix := suffix41) rfl rfl checked40 bound41

def suffix39 : Word := c39 ++ suffix40

private theorem bound39 : Bounds anchor 9984 suffix39 :=
  bounds_append (n := 256) (chunk := c39) (suffix := suffix40) rfl rfl checked39 bound40

def suffix38 : Word := c38 ++ suffix39

private theorem bound38 : Bounds anchor 9728 suffix38 :=
  bounds_append (n := 256) (chunk := c38) (suffix := suffix39) rfl rfl checked38 bound39

def suffix37 : Word := c37 ++ suffix38

private theorem bound37 : Bounds anchor 9472 suffix37 :=
  bounds_append (n := 256) (chunk := c37) (suffix := suffix38) rfl rfl checked37 bound38

def suffix36 : Word := c36 ++ suffix37

private theorem bound36 : Bounds anchor 9216 suffix36 :=
  bounds_append (n := 256) (chunk := c36) (suffix := suffix37) rfl rfl checked36 bound37

def suffix35 : Word := c35 ++ suffix36

private theorem bound35 : Bounds anchor 8960 suffix35 :=
  bounds_append (n := 256) (chunk := c35) (suffix := suffix36) rfl rfl checked35 bound36

def suffix34 : Word := c34 ++ suffix35

private theorem bound34 : Bounds anchor 8704 suffix34 :=
  bounds_append (n := 256) (chunk := c34) (suffix := suffix35) rfl rfl checked34 bound35

def suffix33 : Word := c33 ++ suffix34

private theorem bound33 : Bounds anchor 8448 suffix33 :=
  bounds_append (n := 256) (chunk := c33) (suffix := suffix34) rfl rfl checked33 bound34

def suffix32 : Word := c32 ++ suffix33

private theorem bound32 : Bounds anchor 8192 suffix32 :=
  bounds_append (n := 256) (chunk := c32) (suffix := suffix33) rfl rfl checked32 bound33

def suffix31 : Word := c31 ++ suffix32

private theorem bound31 : Bounds anchor 7936 suffix31 :=
  bounds_append (n := 256) (chunk := c31) (suffix := suffix32) rfl rfl checked31 bound32

def suffix30 : Word := c30 ++ suffix31

private theorem bound30 : Bounds anchor 7680 suffix30 :=
  bounds_append (n := 256) (chunk := c30) (suffix := suffix31) rfl rfl checked30 bound31

def suffix29 : Word := c29 ++ suffix30

private theorem bound29 : Bounds anchor 7424 suffix29 :=
  bounds_append (n := 256) (chunk := c29) (suffix := suffix30) rfl rfl checked29 bound30

def suffix28 : Word := c28 ++ suffix29

private theorem bound28 : Bounds anchor 7168 suffix28 :=
  bounds_append (n := 256) (chunk := c28) (suffix := suffix29) rfl rfl checked28 bound29

def suffix27 : Word := c27 ++ suffix28

private theorem bound27 : Bounds anchor 6912 suffix27 :=
  bounds_append (n := 256) (chunk := c27) (suffix := suffix28) rfl rfl checked27 bound28

def suffix26 : Word := c26 ++ suffix27

private theorem bound26 : Bounds anchor 6656 suffix26 :=
  bounds_append (n := 256) (chunk := c26) (suffix := suffix27) rfl rfl checked26 bound27

def suffix25 : Word := c25 ++ suffix26

private theorem bound25 : Bounds anchor 6400 suffix25 :=
  bounds_append (n := 256) (chunk := c25) (suffix := suffix26) rfl rfl checked25 bound26

def suffix24 : Word := c24 ++ suffix25

private theorem bound24 : Bounds anchor 6144 suffix24 :=
  bounds_append (n := 256) (chunk := c24) (suffix := suffix25) rfl rfl checked24 bound25

def suffix23 : Word := c23 ++ suffix24

private theorem bound23 : Bounds anchor 5888 suffix23 :=
  bounds_append (n := 256) (chunk := c23) (suffix := suffix24) rfl rfl checked23 bound24

def suffix22 : Word := c22 ++ suffix23

private theorem bound22 : Bounds anchor 5632 suffix22 :=
  bounds_append (n := 256) (chunk := c22) (suffix := suffix23) rfl rfl checked22 bound23

def suffix21 : Word := c21 ++ suffix22

private theorem bound21 : Bounds anchor 5376 suffix21 :=
  bounds_append (n := 256) (chunk := c21) (suffix := suffix22) rfl rfl checked21 bound22

def suffix20 : Word := c20 ++ suffix21

private theorem bound20 : Bounds anchor 5120 suffix20 :=
  bounds_append (n := 256) (chunk := c20) (suffix := suffix21) rfl rfl checked20 bound21

def suffix19 : Word := c19 ++ suffix20

private theorem bound19 : Bounds anchor 4864 suffix19 :=
  bounds_append (n := 256) (chunk := c19) (suffix := suffix20) rfl rfl checked19 bound20

def suffix18 : Word := c18 ++ suffix19

private theorem bound18 : Bounds anchor 4608 suffix18 :=
  bounds_append (n := 256) (chunk := c18) (suffix := suffix19) rfl rfl checked18 bound19

def suffix17 : Word := c17 ++ suffix18

private theorem bound17 : Bounds anchor 4352 suffix17 :=
  bounds_append (n := 256) (chunk := c17) (suffix := suffix18) rfl rfl checked17 bound18

def suffix16 : Word := c16 ++ suffix17

private theorem bound16 : Bounds anchor 4096 suffix16 :=
  bounds_append (n := 256) (chunk := c16) (suffix := suffix17) rfl rfl checked16 bound17

def suffix15 : Word := c15 ++ suffix16

private theorem bound15 : Bounds anchor 3840 suffix15 :=
  bounds_append (n := 256) (chunk := c15) (suffix := suffix16) rfl rfl checked15 bound16

def suffix14 : Word := c14 ++ suffix15

private theorem bound14 : Bounds anchor 3584 suffix14 :=
  bounds_append (n := 256) (chunk := c14) (suffix := suffix15) rfl rfl checked14 bound15

def suffix13 : Word := c13 ++ suffix14

private theorem bound13 : Bounds anchor 3328 suffix13 :=
  bounds_append (n := 256) (chunk := c13) (suffix := suffix14) rfl rfl checked13 bound14

def suffix12 : Word := c12 ++ suffix13

private theorem bound12 : Bounds anchor 3072 suffix12 :=
  bounds_append (n := 256) (chunk := c12) (suffix := suffix13) rfl rfl checked12 bound13

def suffix11 : Word := c11 ++ suffix12

private theorem bound11 : Bounds anchor 2816 suffix11 :=
  bounds_append (n := 256) (chunk := c11) (suffix := suffix12) rfl rfl checked11 bound12

def suffix10 : Word := c10 ++ suffix11

private theorem bound10 : Bounds anchor 2560 suffix10 :=
  bounds_append (n := 256) (chunk := c10) (suffix := suffix11) rfl rfl checked10 bound11

def suffix09 : Word := c09 ++ suffix10

private theorem bound09 : Bounds anchor 2304 suffix09 :=
  bounds_append (n := 256) (chunk := c09) (suffix := suffix10) rfl rfl checked09 bound10

def suffix08 : Word := c08 ++ suffix09

private theorem bound08 : Bounds anchor 2048 suffix08 :=
  bounds_append (n := 256) (chunk := c08) (suffix := suffix09) rfl rfl checked08 bound09

def suffix07 : Word := c07 ++ suffix08

private theorem bound07 : Bounds anchor 1792 suffix07 :=
  bounds_append (n := 256) (chunk := c07) (suffix := suffix08) rfl rfl checked07 bound08

def suffix06 : Word := c06 ++ suffix07

private theorem bound06 : Bounds anchor 1536 suffix06 :=
  bounds_append (n := 256) (chunk := c06) (suffix := suffix07) rfl rfl checked06 bound07

def suffix05 : Word := c05 ++ suffix06

private theorem bound05 : Bounds anchor 1280 suffix05 :=
  bounds_append (n := 256) (chunk := c05) (suffix := suffix06) rfl rfl checked05 bound06

def suffix04 : Word := c04 ++ suffix05

private theorem bound04 : Bounds anchor 1024 suffix04 :=
  bounds_append (n := 256) (chunk := c04) (suffix := suffix05) rfl rfl checked04 bound05

def suffix03 : Word := c03 ++ suffix04

private theorem bound03 : Bounds anchor 768 suffix03 :=
  bounds_append (n := 256) (chunk := c03) (suffix := suffix04) rfl rfl checked03 bound04

def suffix02 : Word := c02 ++ suffix03

private theorem bound02 : Bounds anchor 512 suffix02 :=
  bounds_append (n := 256) (chunk := c02) (suffix := suffix03) rfl rfl checked02 bound03

def suffix01 : Word := c01 ++ suffix02

private theorem bound01 : Bounds anchor 256 suffix01 :=
  bounds_append (n := 256) (chunk := c01) (suffix := suffix02) rfl rfl checked01 bound02

def suffix00 : Word := c00 ++ suffix01

private theorem bound00 : Bounds anchor 0 suffix00 :=
  bounds_append (n := 256) (chunk := c00) (suffix := suffix01) rfl rfl checked00 bound01

def witness : Word := suffix00

theorem witness_bounds : Bounds anchor 0 witness := bound00

theorem witness_free : Free 4 witness := free4_of_bounds witness_bounds

theorem witness_length : witness.length = 18614 := by decide +kernel

theorem exists_free_18614 : ∃ w : Word, w.length = 18614 ∧ Free 4 w := ⟨witness, witness_length, witness_free⟩

theorem lowerGoal : Zimin.Words.LowerGoal := lowerGoal_of_free exists_free_18614

theorem lower_prefixes (n : ℕ) (h : n ≤ 18614) : ∃ w : Word, w.length = n ∧ MorphicFree 4 w := free_at_every_lower_length lowerGoal n h

theorem exact_threshold_of_upper (h : Zimin.Words.UpperGoal) : LeastUnavoidable 4 18615 := first_unavoidable_of_bounds lowerGoal h

end Zimin.F42.Lower
