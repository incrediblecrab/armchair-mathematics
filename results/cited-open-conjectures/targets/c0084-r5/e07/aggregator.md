[
  {
    "idea": "Invert the known decisive pairs before changing their bases. Start with the explicit E₈ seed, then the 242 E₈/D₇ pairs, 252 signed Dₙ pairs, and 25 screened E₆ pairs.",
    "why": "This is the cheapest test: decisiveness is preserved and the original reflection degrees can be reused. At the explicit E₈ seed, inversion turns the sole old survivor into a degree-75 witness that loses common right descent 3. The other 31 positive products are the immediate test. The existing evidence favors the assertion; losing this one edge is not a counterexample.",
    "compute": "For an old pair (p,u) with parabolic D and positive witness z, try r∈W_D of length 0–2. Set h=e, or choose h∈W_{D_L(u)} making hpr the left-coset maximum. Put X=(hpr)⁻¹, W=u⁻¹, K=D_R(X)∩D_R(W). Since pr≤p≤z, Z=max(W_{D_L(u)}z)⁻¹ is still a positive witness above X. The complete neighbor list below W is (htpr)⁻¹ for tp≤u, each of degree d_u(tp). Filter by upward length and retention of K.",
    "progress_signal": "A decisive pair with no positive retained product is a certificate: output X,Z,W,K and all eligible degrees. Otherwise record which labels replace the lost survivor and which common descents they retain simultaneously."
  },
  {
    "idea": "Lower the top inside the fibers of the 242 decisive E₈/D₇ pairs, with a left-saturated variant that neutralizes the explicit seed’s survivor.",
    "why": "Shrinking J at fixed endpoints cannot remove the old survivor. Lowering the top can remove the edge or change its degree, and an exact lost-label count screens bases before any witness search.",
    "compute": "Write D={2,…,8}. For each old (X,U), split both endpoint cosets into their 14 maxima for D−{8}; test comparable (x,w) with w<U. Also try x=Xa,w=Ub with ℓ(a)≤2 and 1≤ℓ(b)≤2. At the explicit X=w₀(D) seed, try V=s₁U and w=Vb with 1≤ℓ(b)≤3, starting at b=s₈. For parent top V and v≤w, q_w(v)=q_V(v)+ℓ(V)−ℓ(w)−|{t:tv≤V, tv≰w}|. Count all 120 labels; q_U(x)=0 in the original fiber. Use J=D_R(x)∩D_R(w).",
    "progress_signal": "Keep only zero bases. In the saturated branch s₁ remains a left descent of w, so s₁X cannot gain degree over X. Find a positive witness in [x,w] and recount every actual eligible product, including newly eligible labels."
  },
  {
    "idea": "Test two commuting cuts at once: w=w₀sᵢsⱼ, J=S−{i,j}, for (i,j)=(1,8) in E₈ and (2,4) in even Dₙ, starting at D₈.",
    "why": "These different quotients share one inexpensive exact defect formula. E₈ supplies a certified positive witness before the search; D₈ supplies a certified zero base.",
    "compute": "For v≤w let Bₖ(v)={t:tvωₖ=w₀ωₖ}. The commuting-letter subword test gives q_w(v)=2−|Bᵢ(v)∪Bⱼ(v)|, with at most one label per set. In E₈ let β be the sum of simple roots along 1–3–4–5–6–7–8. At z=max((w₀s_β)W_J) the same label escapes both cuts, so d_w(z)=119 versus ℓ(w)=118. Test zero bases below z first, then all 30,240 maxima. In D₈ start with x=w₀u for the minimal u whose nested weight images are (e₁−e₃, e₁+e₂−e₃−e₄); its distinct escape labels give d_w(x)=54=ℓ(w).",
    "progress_signal": "Find a base with two distinct escaping labels below a witness with at most one. A hit requires two distinct escaping labels at every actual eligible upward product of that base; a label shared by both cuts counts only once."
  },
  {
    "idea": "Unfold the F₄ Table 1 seed into E₆ and test the two intermediate vertices before scanning the rest of the graph.",
    "why": "The candidate witness is two covers above the base, not a reflection neighbor. There are only 2,160 tops in this quotient, and failure of either intermediate-degree test cheaply rejects a top.",
    "compute": "Use K={1,2,4,6}, x=w₀(K), z=s₃s₅x, and (r₁,r₂,r₃)=(s₁s₆,s₃s₅,s₄). Start with w=r₃r₁r₂r₃r₁r₂x, then test all K-maximal tops above z. Count with all 36 E₆ reflections. Require d_w(x)=d_w(s₃x)=d_w(s₅x)=ℓ(w)<d_w(z) before checking the other eligible upward products.",
    "progress_signal": "A top passing the four degree tests realizes the intended split in E₆ itself. It is a counterexample only if every remaining eligible product also has degree ℓ(w); the folded F₄ degrees do not certify this."
  },
  {
    "idea": "Insert two residues into the affine A₃ seed so that its old surviving swap loses two descents simultaneously in affine A₅.",
    "why": "Unlike the tested two-triple translations, this construction forces both losses at one specified product. Only 28 distinct tops are needed for the proposed parameter range.",
    "compute": "Let A=(1,1,1,−1,−1,−1), J={1,2,4,5}, x=(3,2,1−6r,6+6r,5,4)+6kA and w=(3+6m,8,7,11,−12,4−6m)+6hA, with 0≤k,r≤3, −3≤h≤3, 3≤m≤6. Keep x≤w. The upward value swap t₂,₅ loses descents 1 and 5. For L=ℓ(w), count degrees by exact Bruhat tests on periodic swaps with 1≤a≤6, distinct residues and 0<b−a≤2L. This is exhaustive since b−a≤ℓ(t)≤ℓ(v)+ℓ(tv) for v,tv≤w.",
    "progress_signal": "Check first whether t₂,₅x≤w is still positive at a zero base. Any positive upward product can instead supply the witness, but every upward product retaining J must have degree L."
  },
  {
    "idea": "Glue affine D₄ seeds and impose left descents at every center. Start with the 27 two-center replacements, then test block insertions and overlapping stars.",
    "why": "The original seed rejected seven of eight positive products. Left symmetry rules out its sole simple survivor without assuming that any old degree stays positive.",
    "compute": "Use commuting leaves J={0,1,3,4}, x=0134, and commuting centers a,b each bonded by 3 to every leaf. In P=30a4a30a replace each a by a,b,or ab; set w=ab⋆P′⋆x by Demazure multiplication. Extend by inserting bib or bijb at a cut of P, or concatenating length-5–8 prefixes of the two center words with permuted leaves. For the one-center variant use leaves {0,1,3,4,5}, insert a length-4–8 prefix of 30252302 into 30242302, append the leaf maximum by Demazure multiplication, then prepend 2 when length increases. Deduplicate tops. Build full reflection edges by reduced-word deletions, including nonreduced deletion products.",
    "progress_signal": "Keep zero bases with an independently verified positive witness. Since x=w₀(J), an actual upward product tx≤w retains J exactly when D_R(t)∩J is empty. Any positive survivor must be nonsimple; an empty positive eligible list certifies failure."
  },
  {
    "idea": "Vary the base in the triality fold of affine D₄, using the affine G₂ parabolic J={a,c} rather than the previously tested fixed base.",
    "why": "This is a low-cost rank-three search with an exact control: the unperturbed folded seed cbcbca has degree 6 everywhere. It is the perturbation, not that exhausted control, that needs testing.",
    "compute": "Take a=s₁, b=s₂, c=s₀s₃s₄ with bonds m_ab=3, m_bc=6, m_ac=2. For m=1,…,6 set w=max(⟨b⟩(cba)^m(cb)^2W_J). Enumerate each intrinsic folded interval by subwords and obtain all reflection edges by deleting each letter of one reduced word per upper vertex, retaining nonreduced results. Check every J-maximal zero base; propagate positive-witness existence downward by covers.",
    "progress_signal": "Record the first decisive base and the number of positive eligible neighbors. Zero is conclusive only with explicit folded words x,z,w and the full eligible degree list."
  },
  {
    "idea": "Neutralize the known nonsimple E₆ survivor by left saturation, then insert affine node 0 to change the interval.",
    "why": "This targets the surviving reflection itself rather than just simple neighbors. Its root α₂+α₃+α₄ lies in the saturating parabolic, so the old survivor provably has the new base degree.",
    "compute": "Keep x=345613456134131, J={1,3,4,6}, B=45624534132456245341324513426134131. In affine E₆ with 0 joined to 2, insert one or two 0s in distinct internal gaps of B and deduplicate W=w₀({2,3,4})⋆B′⋆w₀(J). Since I_B⊆I_W and d_B(x)=35, keep exactly the tops adding ℓ(W)−35 reflection products at x. Count with affine reflections of length at most 2ℓ(W), using exact Bruhat membership.",
    "progress_signal": "A retained top needs a new positive witness: the old degree-36 vertex is now degree-neutral. Output a hit only after checking every upward tx≤W retaining J, not merely the three products eligible in the old interval."
  },
  {
    "idea": "Fold the symmetric affine A₅ translation family into affine C₃ and compute the top eight layers intrinsically.",
    "why": "The fold exchanges the two decreasing triples, but neither the old base nor its surviving swap transfers directly. This tests the finite A₂ parabolic in C₃, not the previously searched Grassmannian quotient.",
    "compute": "Use generators s₀,b=s₁s₅,c=s₂s₄,s₃ and J={b,c}. Take windows (1+6m,2+6k,3−6m,4+6m,5−6k,6−6m), first (m,k)=(4,0), then k=0 for 1≤m≤6 and |k|<m for 2≤m≤5. Enumerate folded depths 0–8 by covers. Delete each letter of a folded reduced word at every upper vertex, including nonreduced products, to recover all edges in the band. Its upward counts are complete, so q_w(v)=|U(v)|−(ℓ(w)−ℓ(v)). For k=0 the folded length is 10m.",
    "progress_signal": "For each J-maximal zero base in the band, test witness existence separately from eligibility. A positive folded witness and zero defect on the complete eligible upward list certify failure; ambient A₅ degrees are not evidence for either test."
  },
  {
    "idea": "Double the affine A₃ windows to period eight so that the old survivor becomes a two-cover candidate witness in affine A₇.",
    "why": "This plants an explicit nonadjacent candidate, but ranks below the finite E₆ unfolding because the rank is higher and neither endpoint degree is inherited.",
    "compute": "Define E(r,s;u) by entries u(i)+8hᵢ and u(i)+4−8hᵢ at positions i and i+4, with h=(r,r,s,s). Use X=E(p,p;(2,1,4,3)), w=E(r,s;(6,5,7,−8)), Z=s₂s₆X, J={1,3,5,7}, and −2≤p,r,s≤2. Keep X<Z≤w. Count degrees by period-eight swaps with 1≤a≤8, distinct residues and 0<b−a≤2ℓ(w). Test X,Z,s₂X,s₆X first.",
    "progress_signal": "Require d_w(X)=d_w(s₂X)=d_w(s₆X)=ℓ(w)<d_w(Z). Then check every other actual eligible upward swap; the two intermediate vertices alone are not a complete certificate."
  }
]
