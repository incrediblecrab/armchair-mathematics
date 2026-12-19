/-
Pending (December 19, 2026): coding-theory questions from arXiv:2612.21407 (sporadic versus Gold [243, 12, 144] ternary codes; not equivalent) and arXiv:2612.19093 (Conjecture 10, block-length law, odd m ≥ 7). Compiled on lean-sandbox.yml (SporadicGold run 50548885448, BlockLaw run 50544626809, standard axioms; planted defects fail). NOT YET a result: independent review under way. By Claude Opus 5.5.
-/
import Mathlib

/-!
# The sporadic and Gold [243, 12, 144] ternary codes of arXiv:2612.21407 are not equivalent

Source: arXiv:2612.21407 (cs.IT), "Trace-Punctured Ternary Codes from Planar Functions", Section IV-C, Example 20,
and Section IV-E: "The equivalence of the sporadic and Gold [243, 12, 144] codes remains open."

Definitions (as in the paper): K = F_3[X]/(X^6 + X + 2), α = class of X, ρ = α^91, F1(x) = ρ x^30 + x^10 + x^2,
G(x) = x^10, Tr : K → F_3 the absolute trace, H_1 = {x ∈ K : Tr(x) = 1} (243 points), and
C_{F,1} = {(Tr(a x + b F(x)))_{x ∈ H_1} : a, b ∈ K} ⊆ F_3^243.

What is proved here (Claude Opus 5.5, December 19, 2026):
* `sporadic_gold_not_monomially_equivalent`: there is no permutation σ of the 243 coordinates and no nonzero scalars
  s_i such that c ↦ (s_i c_{σ⁻¹(i)})_i maps C_{F1,1} onto C_{G,1} (and none mapping C_{G,1} onto C_{F1,1}).
* `sporadic_gold_not_permutation_equivalent`: the special case s = 1, the permutation equivalence asked about in
  the paper.
The invariant is the dimension of the Schur square C * C = span{c ⊙ c'} (coordinatewise products):
it is at most 68 for the Gold code and at least 71 for the sporadic code (`schurSq_bounds`; the exact values are
68 and 71 by exact elimination over F_3, of which only these two inequalities are needed), and it is invariant
under monomial maps (`finrank_schurSq_map`, proved for any field and length).

How the codes are modelled:
* K is explicit arithmetic on coefficient vectors (`K.mul` = polynomial product reduced by X^6 = 2X + 1); the kernel
  checks that X has multiplicative order exactly 728 (`X_order`) and that z + z^3 + … + z^243 always lies in F_3
  (`traceK_in_F3`), and `tr` reads it off.
* Coordinates: the points of H_1 in increasing order of the code c0 + 3c1 + … + 243c5 (`Hc`; 243 points by
  `Hc_length`). Equivalence questions do not depend on this order.
* `code F` is the F_3-span of the 12 rows (Tr(α^i x))_{x ∈ H_1} and (Tr(α^i F(x)))_{x ∈ H_1}, i = 0..5, all computed
  from the field model. Written step (not formalized): this span equals the paper's C_{F,1}, because Tr is F_3-linear
  and a = Σ a_i α^i, b = Σ b_i α^i with a_i, b_i ∈ F_3, so Tr(a x + b F(x)) = Σ a_i Tr(α^i x) + Σ b_i Tr(α^i F(x)).
  The kernel checks the F_3-linearity of `tr` on all of K in coordinates (`tr_linear`); the F_3-bilinearity of `K.mul`
  in coefficient vectors is read off its defining formula and is not separately formalized.
* Literal data (`HcLit`, the packed rows `RS`, `RG`, and the certificates `bG`, `certG`, `selS`, `invS`) were produced
  by a Python script run on GitHub Actions; every literal is re-checked here by kernel evaluation (`decide +kernel`):
  `Hc_eq`, `checkRows_S`, `checkRows_G` tie the packed rows to the field-model definitions, `checkCertG` and `coverG`
  express every product of two Gold rows through 68 listed products, and `checkInv` exhibits 71 products of sporadic
  rows and a 71 × 71 matrix N with (products at 71 pivot columns) · N = I over F_3.
-/

namespace SporadicGold

def HcLit : List ℕ :=
  [243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485]
def RS : List ℕ :=
  [43594821242980479101455535292930385848482036202365875042762609718995483546861719971737774953415841558395527612832813, 87189642485960958202911070585860771696865758879493973628716181483727511035581666504759321004483051284206762455120821, 87189642485955241297274651393748067966741756569280633680598289929595225617763036940967815051333889268891429890577925, 87187427527069309992927661993349531685088929635572797711605500013406881885570231801691957274324888342979416916385141, 85519563468726567325840779273449964313072422404905316299210667678610690973698354237821130522883123796852521142743365, 36887925667137328470462376017094941871792492171232663497722208223765409155036839976085809575967250549411600287781611, 68413154777344311116693965191153345553708654945099695167640177559991501670950369796622348001853055985267988815879961, 30984047115478849294397916821741263936109926624208735676303602620634482777446389839446501278231055940297015143161055, 73023046119268184284716400520568016222342153691473745719141079598183042488208200699675176846262295049119216533604580, 35145948943726217627793659521967489366368640140114843913321438493994779507602783706104079116760905933235750683140255, 73713750562002159764324714528796283427104378150935900240639538700355317822986396724935393050602612392510417071646920, 7948548172125892268202864953640465134709617622830663967167294798502036685186080286764344003278255487001841490479141]
def RG : List ℕ :=
  [43594821242980479101455535292930385848482036202365875042762609718995483546861719971737774953415841558395527612832813, 87189642485960958202911070585860771696865758879493973628716181483727511035581666504759321004483051284206762455120821, 87189642485955241297274651393748067966741756569280633680598289929595225617763036940967815051333889268891429890577925, 87187427527069309992927661993349531685088929635572797711605500013406881885570231801691957274324888342979416916385141, 85519563468726567325840779273449964313072422404905316299210667678610690973698354237821130522883123796852521142743365, 36887925667137328470462376017094941871792492171232663497722208223765409155036839976085809575967250549411600287781611, 50319459928762665023959951882730776581070185211102242682409752733218795423727164746333480411574753860657742735803615, 37319274140545607187745388635781470519150377745236358577397642979955939239583431016566583900133637569564367718218171, 49391192318397465863077584798449323625854879483840564951072165937371096279880351573326162396516477190223378192259165, 38068618554861137284589005911290340612647197687744448895403973221633654474871060951659291191077842048967933925082321, 16986626183657075795234183530868386988108938800296170625871402912171284124598935088980182664251855856452180688407664, 82277797881778273491321707292996715802808533307373897796520037789291112098162738436885020704313282096357582717459207]
def bG : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 2), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 3), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 7), (5, 11), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 8), (8, 9), (8, 10), (8, 11), (9, 9), (9, 10), (9, 11), (10, 10), (10, 11), (11, 11)]
def certG : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(0, 0, [(0, 0, 1)]), (0, 1, [(0, 1, 1)]), (0, 2, [(0, 2, 1)]), (0, 3, [(0, 3, 1)]), (0, 4, [(0, 4, 1)]), (0, 5, [(0, 5, 1)]), (0, 6, [(0, 6, 1)]), (0, 7, [(0, 7, 1)]), (0, 8, [(0, 8, 1)]), (0, 9, [(0, 9, 1)]), (0, 10, [(0, 10, 1)]), (0, 11, [(0, 11, 1)]), (1, 1, [(1, 1, 1)]), (1, 2, [(1, 2, 1)]), (1, 3, [(1, 3, 1)]), (1, 4, [(1, 4, 1)]), (1, 5, [(1, 5, 1)]), (1, 6, [(1, 6, 1)]), (1, 7, [(1, 7, 1)]), (1, 8, [(1, 8, 1)]), (1, 9, [(1, 9, 1)]), (1, 10, [(1, 10, 1)]), (1, 11, [(1, 11, 1)]), (2, 2, [(2, 2, 1)]), (2, 3, [(2, 3, 1)]), (2, 4, [(0, 0, 2), (0, 1, 1), (0, 3, 2), (0, 4, 1), (0, 5, 2), (0, 6, 2), (0, 7, 2), (0, 8, 2), (0, 9, 2), (1, 2, 1), (1, 3, 1), (1, 4, 2), (1, 5, 2), (2, 2, 1), (2, 3, 2)]), (2, 5, [(2, 5, 1)]), (2, 6, [(2, 6, 1)]), (2, 7, [(2, 7, 1)]), (2, 8, [(2, 8, 1)]), (2, 9, [(2, 9, 1)]), (2, 10, [(2, 10, 1)]), (2, 11, [(2, 11, 1)]), (3, 3, [(3, 3, 1)]), (3, 4, [(0, 0, 1), (0, 1, 2), (0, 2, 1), (0, 3, 2), (0, 6, 2), (0, 7, 2), (0, 10, 2), (1, 1, 2), (1, 2, 1), (1, 3, 1), (1, 4, 1), (2, 2, 2), (2, 3, 2), (2, 5, 1), (3, 3, 2)]), (3, 5, [(0, 0, 1), (0, 1, 1), (0, 2, 1), (0, 4, 1), (0, 5, 2), (0, 9, 1), (1, 1, 1), (1, 2, 2), (2, 2, 2), (2, 3, 1), (2, 5, 1), (3, 3, 2)]), (3, 6, [(3, 6, 1)]), (3, 7, [(3, 7, 1)]), (3, 8, [(3, 8, 1)]), (3, 9, [(3, 9, 1)]), (3, 10, [(3, 10, 1)]), (3, 11, [(3, 11, 1)]), (4, 4, [(0, 0, 1), (0, 1, 1), (0, 2, 1), (0, 4, 2), (0, 6, 2), (0, 8, 1), (0, 9, 1), (0, 10, 2), (1, 1, 1), (1, 2, 2), (1, 3, 1), (1, 4, 2), (1, 5, 1), (2, 3, 1), (2, 5, 1), (3, 3, 1)]), (4, 5, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 2), (0, 5, 2), (0, 6, 2), (0, 7, 2), (1, 1, 1), (1, 3, 2), (1, 4, 1), (1, 5, 1), (2, 2, 1), (2, 5, 2), (3, 3, 2)]), (4, 6, [(4, 6, 1)]), (4, 7, [(4, 7, 1)]), (4, 8, [(4, 8, 1)]), (4, 9, [(4, 9, 1)]), (4, 10, [(4, 10, 1)]), (4, 11, [(4, 11, 1)]), (5, 5, [(0, 0, 1), (0, 1, 1), (0, 3, 2), (0, 5, 2), (0, 6, 1), (0, 8, 1), (0, 10, 2), (0, 11, 1), (1, 1, 1), (1, 2, 1), (1, 4, 2), (1, 5, 2), (2, 2, 1), (2, 3, 1), (2, 5, 1)]), (5, 6, [(0, 6, 1), (0, 7, 1), (0, 8, 1), (0, 9, 2), (0, 11, 2), (1, 6, 2), (1, 7, 1), (1, 8, 1), (2, 6, 2), (2, 8, 1), (3, 6, 1), (3, 7, 2), (3, 8, 2), (3, 9, 1), (3, 10, 2), (4, 8, 1), (4, 10, 1)]), (5, 7, [(5, 7, 1)]), (5, 8, [(0, 6, 1), (0, 8, 1), (0, 10, 2), (0, 11, 2), (1, 7, 1), (1, 8, 1), (1, 10, 1), (2, 7, 1), (2, 8, 2), (2, 9, 2), (2, 10, 1), (3, 6, 2), (3, 8, 2), (3, 10, 1), (3, 11, 2), (4, 6, 1), (4, 7, 2), (4, 9, 2), (4, 10, 1), (4, 11, 2), (5, 7, 1)]), (5, 9, [(0, 6, 1), (0, 11, 1), (1, 7, 2), (1, 8, 1), (1, 10, 1), (1, 11, 1), (2, 7, 2), (2, 11, 1), (3, 6, 1), (3, 7, 2), (3, 11, 1), (4, 7, 1), (4, 8, 2), (4, 9, 1), (4, 11, 2), (5, 7, 2)]), (5, 10, [(0, 6, 2), (0, 7, 2), (0, 9, 1), (0, 11, 1), (1, 6, 1), (1, 8, 2), (1, 9, 2), (1, 10, 2), (1, 11, 1), (2, 6, 1), (2, 9, 2), (2, 10, 2), (3, 6, 2), (3, 7, 1), (3, 8, 2), (3, 9, 2), (4, 6, 1), (4, 7, 2), (4, 8, 1), (4, 9, 1), (4, 11, 2), (5, 7, 1)]), (5, 11, [(5, 11, 1)]), (6, 6, [(6, 6, 1)]), (6, 7, [(6, 7, 1)]), (6, 8, [(6, 8, 1)]), (6, 9, [(6, 9, 1)]), (6, 10, [(6, 10, 1)]), (6, 11, [(6, 11, 1)]), (7, 7, [(7, 7, 1)]), (7, 8, [(7, 8, 1)]), (7, 9, [(7, 9, 1)]), (7, 10, [(7, 10, 1)]), (7, 11, [(7, 11, 1)]), (8, 8, [(8, 8, 1)]), (8, 9, [(8, 9, 1)]), (8, 10, [(8, 10, 1)]), (8, 11, [(8, 11, 1)]), (9, 9, [(9, 9, 1)]), (9, 10, [(9, 10, 1)]), (9, 11, [(9, 11, 1)]), (10, 10, [(10, 10, 1)]), (10, 11, [(10, 11, 1)]), (11, 11, [(11, 11, 1)])]

def selS : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 2), (2, 3), (2, 4), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 11), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 8), (8, 9), (8, 10), (8, 11), (9, 9), (9, 10), (9, 11), (10, 10), (10, 11), (11, 11)]
def invS : List (ℕ × ℕ) :=
  [(0, 1332817610892979383239519997663126), (81, 6426158261745195330911668321233776), (27, 1594487262233302024849740216412825), (9, 6634693944924908510173346707592672), (3, 2366230511257160738278852003161078), (1, 5200357157990259999068664046436052), (4, 1522181023090024762454671712958682), (2, 3985810679856759248595256108703386), (6, 578052879535397668064814045708747), (28, 2719466201643088361315551944460620), (10, 4981278261891456485460151751528132), (18, 4173548153882711778011353186228606), (162, 413433886171620156975701), (108, 714227321450478619489594), (90, 150987801472886196257546), (84, 4947112221690044714359973543069362), (82, 6274738606119261990036775423733435), (85, 4467203580268011926966950821986670), (83, 6072826470753661632274320984740350), (87, 725314456930816014241097893096085), (109, 472331878332106594644915), (91, 6091558349641484164520), (99, 556494732748575633183015), (54, 1527309867904259894861124150088635), (36, 2012878353028508941569046266619066), (30, 7221708499820937497037429620580816), (31, 24668348449923384447013582959832), (29, 906278282631644893332861851589358), (33, 3446589515066756745680870676871169), (55, 461741738427498229305138554566133), (37, 3677051685103772087242320449909568), (45, 4889045853624692105752167428964363), (12, 994638371067214812993294317207352), (13, 7110958824283146667544596504354074), (11, 6750446789787956286852154611704345), (15, 7418952168866448098014736632963381), (39, 2500760898267393071563359657520667), (19, 1930325916201291253288789556531737), (57, 2151702427997975769658698624831778), (7, 500133690297921816142472614860417), (5, 656230311672471356807366966969400), (63, 1841020042269379378219057564105247), (93, 236235999583105249884680), (189, 821786737133006109287), (21, 1201604365950306299461707018513680), (111, 211170803000217327237073), (135, 494896859922465309500817), (117, 522403168158446349380859), (163, 343957459386038180014509), (165, 240180889477955033826347), (8, 1404500363944101386878614657261889), (14, 3916718278386261610923998705731090), (16, 6507435026926174533334793189776535), (32, 3742184458546658448154704610618812), (24, 6809759312005795159741549303199596), (22, 1492359114289386137553052486199427), (20, 1629140796651308096196770572320647), (34, 2925230866191946228262370093424397), (38, 1103259805425947412244444947743103), (42, 4858338078646322792561810372602589), (40, 4022502020287983259502939189281581), (46, 1092450617877681193020090214881346), (48, 5089243546435752224731587050736358), (58, 5264808849550120207309537046152038), (56, 2872711154739790952088791023870281), (60, 86538068727835116625002364777033), (64, 5058700066807892351596046057847429), (72, 562097223919720503284084425950109), (88, 522389469162874353696098759687050), (66, 4088751748110429667678351472769449), (86, 4356856249273586313936173165615626)]
/-! ## The field K = F_3[X]/(X^6 + X + 2) as explicit arithmetic

An element is stored as its six coefficients `c0 … c5` (coefficient of X^i, each kept in {0,1,2}).
Multiplication is the polynomial product followed by the reduction X^6 = 2X + 1 (that is X^6 + X + 2 = 0 over F_3),
which gives X^(6+k) = 2X^(k+1) + X^k for k = 0..4. The trace is Tr(z) = z + z^3 + z^9 + z^27 + z^81 + z^243, computed
by repeated cubing; `traceK_in_F3` checks that it always lands in F_3 (coefficients 1..5 vanish), and `tr` reads it off. -/

structure K where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ

namespace K

def one : K := ⟨1, 0, 0, 0, 0, 0⟩
/-- α, the class of X. -/
def X : K := ⟨0, 1, 0, 0, 0, 0⟩

def add (x y : K) : K :=
  ⟨(x.c0 + y.c0) % 3, (x.c1 + y.c1) % 3, (x.c2 + y.c2) % 3, (x.c3 + y.c3) % 3, (x.c4 + y.c4) % 3,
    (x.c5 + y.c5) % 3⟩

def mul (x y : K) : K :=
  let e0 := x.c0 * y.c0
  let e1 := x.c0 * y.c1 + x.c1 * y.c0
  let e2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let e3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let e4 := x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0
  let e5 := x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0
  let e6 := x.c1 * y.c5 + x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2 + x.c5 * y.c1
  let e7 := x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2
  let e8 := x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  let e9 := x.c4 * y.c5 + x.c5 * y.c4
  let e10 := x.c5 * y.c5
  ⟨(e0 + e6) % 3, (e1 + 2 * e6 + e7) % 3, (e2 + 2 * e7 + e8) % 3, (e3 + 2 * e8 + e9) % 3,
    (e4 + 2 * e9 + e10) % 3, (e5 + 2 * e10) % 3⟩

/-- x^n by repeated multiplication. -/
def pow (x : K) : ℕ → K
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- z ↦ z^3 (Frobenius). -/
def frob (z : K) : K := mul (mul z z) z

/-- Tr(z) = z + z^3 + z^9 + z^27 + z^81 + z^243 as an element of K. -/
def traceK (z : K) : K :=
  add (add (add (add (add z (frob z)) (frob (frob z))) (frob (frob (frob z))))
    (frob (frob (frob (frob z))))) (frob (frob (frob (frob (frob z)))))

/-- The absolute trace, read off as its constant coefficient (see `traceK_in_F3`). -/
def tr (z : K) : ℕ := (traceK z).c0

/-- The element with base-3 code n = c0 + 3 c1 + … + 243 c5. -/
def ofCode (n : ℕ) : K := ⟨n % 3, n / 3 % 3, n / 9 % 3, n / 27 % 3, n / 81 % 3, n / 243 % 3⟩

def toL (x : K) : List ℕ := [x.c0, x.c1, x.c2, x.c3, x.c4, x.c5]

end K

/-- ρ = α^91. -/
def rho : K := K.pow K.X 91

/-- The sporadic polynomial F1(x) = ρ x^30 + x^10 + x^2. -/
def F1 (x : K) : K := K.add (K.add (K.mul rho (K.pow x 30)) (K.pow x 10)) (K.pow x 2)

/-- The Gold function G(x) = x^10 = x^(3^2+1). -/
def Gold (x : K) : K := K.pow x 10

/-- H_1 = {x ∈ K : Tr(x) = 1}, as the increasing list of codes; coordinate j of the codes is the element `Hc[j]`. -/
def Hc : List ℕ := (List.range 729).filter (fun n => K.tr (K.ofCode n) == 1)

/-- The point of H_1 at coordinate j. -/
def xAt (j : ℕ) : K := K.ofCode (Hc.getD j 0)

/-- Generator row i (0 ≤ i < 12) of C_{F,1} at coordinate j: Tr(α^i x_j) for i < 6, Tr(α^(i-6) F(x_j)) for i ≥ 6. -/
def codeRow (F : K → K) (i j : ℕ) : ℕ :=
  if i < 6 then K.tr (K.mul (K.pow K.X i) (xAt j)) else K.tr (K.mul (K.pow K.X (i - 6)) (F (xAt j)))


/-! ## Boolean checks evaluated by the kernel (`decide +kernel`), on natural numbers only -/

/-- Digit j of the base-3 packed row r. -/
def ent (r j : ℕ) : ℕ := r / 3 ^ j % 3

/-- Entry j of packed row i of the list R. -/
def vent (R : List ℕ) (i j : ℕ) : ℕ := ent (R.getD i 0) j

/-- Column j (the point with code n) of the generator matrix of C_{F,1} agrees with the packed rows R. -/
def colOK (F : K → K) (R : List ℕ) (j n : ℕ) : Bool :=
  (List.range 6).all fun i =>
    K.tr (K.mul (K.pow K.X i) (K.ofCode n)) == ent (R.getD i 0) j &&
    K.tr (K.mul (K.pow K.X i) (F (K.ofCode n))) == ent (R.getD (i + 6) 0) j

def checkRows (F : K → K) (R : List ℕ) : Bool :=
  (List.range 243).all fun j => colOK F R j (HcLit.getD j 0)

/-- Certificate entry (i, k, L): every term (a, b, c) of L has (a, b) in the basis list bG, and
row_i * row_k = Σ c · row_a * row_b coordinatewise mod 3. -/
def entryOK (R : List ℕ) (i k : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  L.all (fun t => bG.any fun p => p.1 == t.1 && p.2 == t.2.1) &&
  (List.range 243).all fun j =>
    (L.map fun t => t.2.2 * (vent R t.1 j * vent R t.2.1 j)).sum % 3 == (vent R i j * vent R k j) % 3

def checkCertG : Bool := certG.all fun e => entryOK RG e.1 e.2.1 e.2.2

def coverG : Bool :=
  (List.range 12).all fun i => (List.range 12).all fun k =>
    decide (k < i) || certG.any fun e => e.1 == i && e.2.1 == k

/-- Row k of (selected products at the pivot columns) · N is the k-th unit vector. -/
def invOK (R : List ℕ) (k a b : ℕ) : Bool :=
  (List.range 71).all fun l =>
    (invS.map fun q => vent R a (q.1 % 243) * vent R b (q.1 % 243) * ent q.2 l).sum % 3 ==
      if k = l then 1 else 0

def checkInv : Bool :=
  (List.range 71).all fun k => invOK RS k ((selS.getD k (0, 0)).1 % 12) ((selS.getD k (0, 0)).2 % 12)


/-! ## Kernel-checked facts about the field model -/

/-- α = X has multiplicative order exactly 728 = 3^6 - 1 (728 = 2^3 · 7 · 13), so X^6 + X + 2 is primitive and K is the field F_729. -/
theorem X_order : (K.pow K.X 728).toL = K.one.toL ∧ (K.pow K.X 364).toL ≠ K.one.toL ∧
    (K.pow K.X 104).toL ≠ K.one.toL ∧ (K.pow K.X 56).toL ≠ K.one.toL := by decide +kernel

/-- For every z ∈ K, z + z^3 + … + z^243 lies in F_3. -/
theorem traceK_in_F3 : (List.range 729).all (fun n =>
    (K.traceK (K.ofCode n)).c1 == 0 && (K.traceK (K.ofCode n)).c2 == 0 && (K.traceK (K.ofCode n)).c3 == 0 &&
    (K.traceK (K.ofCode n)).c4 == 0 && (K.traceK (K.ofCode n)).c5 == 0) = true := by decide +kernel

/-- Tr is F_3-linear on K: Tr(z) = Σ_j z_j Tr(α^j) for every z = Σ_j z_j α^j (all 729 elements). -/
theorem tr_linear : (List.range 729).all (fun n =>
    K.tr (K.ofCode n) == (n % 3 * K.tr (K.pow K.X 0) + n / 3 % 3 * K.tr (K.pow K.X 1) +
      n / 9 % 3 * K.tr (K.pow K.X 2) + n / 27 % 3 * K.tr (K.pow K.X 3) + n / 81 % 3 * K.tr (K.pow K.X 4) +
      n / 243 % 3 * K.tr (K.pow K.X 5)) % 3) = true := by decide +kernel

theorem Hc_eq : Hc = HcLit := by decide +kernel

theorem Hc_length : Hc.length = 243 := by rw [Hc_eq]; rfl

theorem checkRows_S : checkRows F1 RS = true := by decide +kernel

theorem checkRows_G : checkRows Gold RG = true := by decide +kernel

theorem checkCertG_true : checkCertG = true := by decide +kernel

theorem coverG_true : coverG = true := by decide +kernel

theorem checkInv_true : checkInv = true := by decide +kernel

/-! ## Linear algebra: Schur squares and monomial maps (general) -/

open Module Pointwise

section General
variable {n : ℕ} {R : Type*} [CommRing R]

/-- Schur square of a code: the span of all coordinatewise products c * c' of codewords. -/
def schurSq (C : Submodule R (Fin n → R)) : Submodule R (Fin n → R) :=
  Submodule.span R {w | ∃ c ∈ C, ∃ c' ∈ C, c * c' = w}

/-- The monomial map c ↦ (s_i · c_{σ⁻¹ i})_i (permutation σ of the coordinates, then scaling by s). -/
def monoMap (σ : Equiv.Perm (Fin n)) (s : Fin n → R) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun c i := s i * c (σ.symm i)
  map_add' c d := by funext i; simp only [Pi.add_apply, mul_add]
  map_smul' a c := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem monoMap_apply (σ : Equiv.Perm (Fin n)) (s : Fin n → R) (c : Fin n → R) (i : Fin n) :
    monoMap σ s c i = s i * c (σ.symm i) := rfl

/-- The coordinate permutation c ↦ c ∘ σ⁻¹ (all scalars 1). -/
def permMap (σ : Equiv.Perm (Fin n)) : (Fin n → R) →ₗ[R] (Fin n → R) := monoMap σ (fun _ => 1)

theorem permMap_apply (σ : Equiv.Perm (Fin n)) (c : Fin n → R) (i : Fin n) :
    permMap σ c i = c (σ.symm i) := by
  simp [permMap, monoMap_apply]

theorem schurSq_eq_mul (C : Submodule R (Fin n → R)) : schurSq C = C * C := by
  rw [Submodule.mul_eq_span_mul_set]
  unfold schurSq
  congr 1

/-- The Schur square of span S is spanned by the products of pairs of elements of S. -/
theorem schurSq_span (S : Set (Fin n → R)) :
    schurSq (Submodule.span R S) = Submodule.span R (S * S) := by
  rw [schurSq_eq_mul, Submodule.span_mul_span]

end General

/-- The dimension of the Schur square is invariant under monomial maps. -/
theorem finrank_schurSq_map {n : ℕ} {R : Type*} [Field R] (σ : Equiv.Perm (Fin n)) (s : Fin n → R)
    (hs : ∀ i, s i ≠ 0) (A : Submodule R (Fin n → R)) :
    finrank R (schurSq (A.map (monoMap σ s))) = finrank R (schurSq A) := by
  have key : schurSq (A.map (monoMap σ s)) = (schurSq A).map (monoMap σ (fun i => s i ^ 2)) := by
    unfold schurSq
    rw [Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨d, hd, d', hd', rfl⟩
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hd
      obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.mp hd'
      refine ⟨c * c', ⟨c, hc, c', hc', rfl⟩, ?_⟩
      funext i
      simp only [monoMap_apply, Pi.mul_apply]
      ring
    · rintro ⟨_, ⟨c, hc, c', hc', rfl⟩, rfl⟩
      refine ⟨monoMap σ s c, Submodule.mem_map_of_mem hc, monoMap σ s c',
        Submodule.mem_map_of_mem hc', ?_⟩
      funext i
      simp only [monoMap_apply, Pi.mul_apply]
      ring
  have hinj : Function.Injective (monoMap σ (fun i => s i ^ 2)) := by
    intro v w h
    funext j
    have h2 : s (σ j) ^ 2 ≠ 0 := pow_ne_zero 2 (hs _)
    have h3 := congrFun h (σ j)
    simp only [monoMap_apply, Equiv.symm_apply_apply] at h3
    exact mul_left_cancel₀ h2 h3
  rw [key]
  exact (Submodule.equivMapOfInjective _ hinj (schurSq A)).finrank_eq.symm

/-! ## The two codes -/

abbrev V := Fin 243 → ZMod 3

/-- Packed row i of R as a vector of F_3^243. -/
def vec (R : List ℕ) (i : ℕ) : V := fun j => (vent R i j : ZMod 3)

/-- Generator row i (i < 12) of C_{F,1}, computed from the field model. -/
def genRow (F : K → K) (i : Fin 12) : V := fun j => (codeRow F i j : ZMod 3)

/-- The code C_{F,1} = span of the 12 generator rows (Tr(α^i x))_{x ∈ H_1}, (Tr(α^i F(x)))_{x ∈ H_1}, i = 0..5.
By F_3-linearity of Tr this is {(Tr(a x + b F(x)))_{x ∈ H_1} : a, b ∈ K}. -/
def code (F : K → K) : Submodule (ZMod 3) V := Submodule.span (ZMod 3) (Set.range (genRow F))

theorem genRow_eq (F : K → K) (R : List ℕ) (hH : Hc = HcLit) (h : checkRows F R = true) :
    genRow F = fun i : Fin 12 => vec R i := by
  funext i j
  simp only [genRow, vec]
  refine congrArg (Nat.cast : ℕ → ZMod 3) ?_
  have hj := j.isLt
  have hi := i.isLt
  unfold checkRows at h
  rw [List.all_eq_true] at h
  have hc := h j (List.mem_range.mpr hj)
  unfold colOK at hc
  rw [List.all_eq_true] at hc
  simp only [codeRow, xAt, vent, hH]
  split_ifs with h6
  · have := hc i (List.mem_range.mpr h6)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  · have := hc (i - 6) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [show (i : ℕ) - 6 + 6 = i by omega] at this
    exact this.2

theorem vec_mem_code (F : K → K) (R : List ℕ) (hH : Hc = HcLit) (h : checkRows F R = true) (a : ℕ) :
    vec R (a % 12) ∈ code F := by
  unfold code
  rw [genRow_eq F R hH h]
  exact Submodule.subset_span ⟨⟨a % 12, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-! ## List and cast helpers -/

theorem list_sum_mem' {α : Type*} {W : Submodule (ZMod 3) V} (L : List α) (f : α → V)
    (h : ∀ a ∈ L, f a ∈ W) : (L.map f).sum ∈ W := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons]
    exact W.add_mem (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem list_sum_apply' {α : Type*} (L : List α) (f : α → V) (j : Fin 243) :
    (L.map f).sum j = (L.map fun a => f a j).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem list_cast_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map fun a => (f a : ZMod 3)).sum = (((L.map f).sum : ℕ) : ZMod 3) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem sum_getD {M : Type*} [AddCommMonoid M] {α : Type*} (f : α → M) (d : α) :
    ∀ L : List α, ∑ m ∈ Finset.range L.length, f (L.getD m d) = (L.map f).sum
  | [] => by simp
  | a :: L => by
    have ih := sum_getD f d L
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
      List.map_cons, List.sum_cons, ih]
    exact add_comm _ _

theorem sum_getD' {M : Type*} [AddCommMonoid M] {α : Type*} (f : α → M) (d : α) (L : List α) (k : ℕ)
    (h : L.length = k) : ∑ m ∈ Finset.range k, f (L.getD m d) = (L.map f).sum := by
  subst h
  exact sum_getD f d L

/-! ## Gold: the Schur square has dimension at most 68 -/

/-- The span of the 68 listed products of Gold rows. -/
def WG : Submodule (ZMod 3) V :=
  Submodule.span (ZMod 3) ↑((bG.map fun p => vec RG p.1 * vec RG p.2).toFinset)

theorem bG_length : bG.length = 68 := rfl

theorem memWG_of (hcert : checkCertG = true) (hcov : coverG = true) (i k : ℕ) (hi : i < 12)
    (hk : k < 12) (hik : i ≤ k) : vec RG i * vec RG k ∈ WG := by
  unfold coverG at hcov
  rw [List.all_eq_true] at hcov
  have h1 := hcov i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h2
  rcases h2 with h2 | ⟨e, he, hei, hek⟩
  · omega
  unfold checkCertG at hcert
  rw [List.all_eq_true] at hcert
  have h3 := hcert e he
  rw [hei, hek] at h3
  unfold entryOK at h3
  simp only [Bool.and_eq_true, List.all_eq_true] at h3
  obtain ⟨hbasis, hcoord⟩ := h3
  have key : ∀ j : Fin 243, ((vent RG i j * vent RG k j : ℕ) : ZMod 3) =
      (((e.2.2.map fun t => t.2.2 * (vent RG t.1 j * vent RG t.2.1 j)).sum : ℕ) : ZMod 3) := by
    intro j
    rw [ZMod.natCast_eq_natCast_iff']
    exact (beq_iff_eq.mp (hcoord j (List.mem_range.mpr j.isLt))).symm
  have hsum : vec RG i * vec RG k =
      (e.2.2.map fun t => ((t.2.2 : ℕ) : ZMod 3) • (vec RG t.1 * vec RG t.2.1)).sum := by
    funext j
    show (vent RG i j : ZMod 3) * (vent RG k j : ZMod 3) = _
    rw [← Nat.cast_mul, key j, list_sum_apply', ← list_cast_sum]
    refine congrArg List.sum ?_
    apply List.map_congr_left
    intro t _
    simp only [vec, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Nat.cast_mul]
  rw [hsum]
  apply list_sum_mem'
  intro t ht
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hb := hbasis t ht
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨p, hp, hp1, hp2⟩ := hb
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨p, hp, by simp only [hp1, hp2]⟩

theorem schurSq_gold_le (hH : Hc = HcLit) (hrows : checkRows Gold RG = true)
    (hcert : checkCertG = true) (hcov : coverG = true) :
    finrank (ZMod 3) (schurSq (code Gold)) ≤ 68 := by
  have hle : schurSq (code Gold) ≤ WG := by
    unfold code
    rw [genRow_eq Gold RG hH hrows, schurSq_span, Submodule.span_le]
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
    rcases le_total (i : ℕ) k with h | h
    · exact memWG_of hcert hcov i k i.isLt k.isLt h
    · rw [mul_comm]
      exact memWG_of hcert hcov k i k.isLt i.isLt h
  calc finrank (ZMod 3) (schurSq (code Gold)) ≤ finrank (ZMod 3) WG := Submodule.finrank_mono hle
    _ ≤ 68 := by
      unfold WG
      refine le_trans (finrank_span_finset_le_card _) ?_
      refine le_trans (List.toFinset_card_le _) ?_
      simp only [List.length_map, bG_length, le_refl]

/-! ## Sporadic: the Schur square has dimension at least 71 -/

/-- The 71 selected products of sporadic rows. -/
def pS (k : Fin 71) : V :=
  vec RS ((selS.getD k (0, 0)).1 % 12) * vec RS ((selS.getD k (0, 0)).2 % 12)

def piTerm (v : V) (l : ℕ) (q : ℕ × ℕ) : ZMod 3 :=
  v ⟨q.1 % 243, Nat.mod_lt _ (by norm_num)⟩ * (ent q.2 l : ZMod 3)

/-- v ↦ (v restricted to the 71 pivot columns) · N. -/
def piS : V →ₗ[ZMod 3] (Fin 71 → ZMod 3) where
  toFun v l := ∑ m : Fin 71, piTerm v l (invS.getD m (0, 0))
  map_add' v w := by
    funext l
    simp only [piTerm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext l
    simp only [piTerm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem piS_pS (hinv : checkInv = true) (k : Fin 71) : piS (pS k) = Pi.single k 1 := by
  funext l
  unfold checkInv at hinv
  rw [List.all_eq_true] at hinv
  have h1 := hinv k (List.mem_range.mpr k.isLt)
  unfold invOK at h1
  rw [List.all_eq_true] at h1
  have h3 := beq_iff_eq.mp (h1 l (List.mem_range.mpr l.isLt))
  have hL : piS (pS k) l = (((invS.map fun q => vent RS ((selS.getD k (0, 0)).1 % 12) (q.1 % 243) *
      vent RS ((selS.getD k (0, 0)).2 % 12) (q.1 % 243) * ent q.2 l).sum : ℕ) : ZMod 3) := by
    show ∑ m : Fin 71, piTerm (pS k) l (invS.getD m (0, 0)) = _
    rw [Fin.sum_univ_eq_sum_range (fun m => piTerm (pS k) l (invS.getD m (0, 0))) 71,
      sum_getD' (piTerm (pS k) l) (0, 0) invS 71 rfl, ← list_cast_sum]
    refine congrArg List.sum ?_
    apply List.map_congr_left
    intro q _
    simp only [piTerm, pS, vec, Pi.mul_apply, Nat.cast_mul]
  rw [hL, ← ZMod.natCast_mod, h3, Pi.single_apply]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have hne : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    simp [hne, Ne.symm hkl]

theorem pS_linInd (hinv : checkInv = true) : LinearIndependent (ZMod 3) pS := by
  apply LinearIndependent.of_comp piS
  have : (piS ∘ pS) = ⇑(Pi.basisFun (ZMod 3) (Fin 71)) := by
    funext k
    simp only [Function.comp_apply, Pi.basisFun_apply]
    exact piS_pS hinv k
  rw [this]
  exact (Pi.basisFun (ZMod 3) (Fin 71)).linearIndependent

theorem schurSq_spor_ge (hH : Hc = HcLit) (hrows : checkRows F1 RS = true) (hinv : checkInv = true) :
    71 ≤ finrank (ZMod 3) (schurSq (code F1)) := by
  have hle : Submodule.span (ZMod 3) (Set.range pS) ≤ schurSq (code F1) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    apply Submodule.subset_span
    exact ⟨_, vec_mem_code F1 RS hH hrows _, _, vec_mem_code F1 RS hH hrows _, rfl⟩
  calc 71 = Fintype.card (Fin 71) := (Fintype.card_fin 71).symm
    _ = finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range pS)) :=
        (finrank_span_eq_card (pS_linInd hinv)).symm
    _ ≤ _ := Submodule.finrank_mono hle

/-! ## Main theorem, from the kernel-checked facts -/

theorem not_equiv_of_checks (hH : Hc = HcLit) (hS : checkRows F1 RS = true)
    (hG : checkRows Gold RG = true) (hc : checkCertG = true) (hv : coverG = true)
    (hi : checkInv = true) :
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code F1).map (monoMap σ s) = code Gold) ∧
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code Gold).map (monoMap σ s) = code F1) := by
  have h2 := schurSq_gold_le hH hG hc hv
  have h3 := schurSq_spor_ge hH hS hi
  constructor
  · rintro ⟨σ, s, hs, h⟩
    have h1 := finrank_schurSq_map σ s hs (code F1)
    rw [h] at h1
    omega
  · rintro ⟨σ, s, hs, h⟩
    have h1 := finrank_schurSq_map σ s hs (code Gold)
    rw [h] at h1
    omega

/-! ## Main results -/

/-- The two Schur-square bounds: dim (C_G * C_G) ≤ 68 and dim (C_F1 * C_F1) ≥ 71. -/
theorem schurSq_bounds :
    finrank (ZMod 3) (schurSq (code Gold)) ≤ 68 ∧ 71 ≤ finrank (ZMod 3) (schurSq (code F1)) :=
  ⟨schurSq_gold_le Hc_eq checkRows_G checkCertG_true coverG_true,
    schurSq_spor_ge Hc_eq checkRows_S checkInv_true⟩

/-- **Main theorem.** No monomial map (a permutation σ of the 243 coordinates composed with nonzero scalars s_i)
carries the sporadic code C_{F1,1} of arXiv:2612.21407, Example 20, onto the Gold code C_{G,1} (G(x) = x^10),
and none carries the Gold code onto the sporadic code. -/
theorem sporadic_gold_not_monomially_equivalent :
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code F1).map (monoMap σ s) = code Gold) ∧
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code Gold).map (monoMap σ s) = code F1) :=
  not_equiv_of_checks Hc_eq checkRows_S checkRows_G checkCertG_true coverG_true checkInv_true

/-- **Permutation equivalence (the notion of the paper).** No permutation of the coordinates carries the
sporadic code onto the Gold code. -/
theorem sporadic_gold_not_permutation_equivalent :
    ¬ ∃ σ : Equiv.Perm (Fin 243), (code F1).map (permMap σ) = code Gold :=
  fun ⟨σ, h⟩ => sporadic_gold_not_monomially_equivalent.1 ⟨σ, fun _ => 1, fun _ => one_ne_zero, h⟩

end SporadicGold

#print axioms SporadicGold.sporadic_gold_not_monomially_equivalent
#print axioms SporadicGold.sporadic_gold_not_permutation_equivalent
#print axioms SporadicGold.schurSq_bounds
#print axioms SporadicGold.X_order
#print axioms SporadicGold.traceK_in_F3
#print axioms SporadicGold.tr_linear
