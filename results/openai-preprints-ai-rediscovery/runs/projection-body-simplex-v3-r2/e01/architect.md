{
  "direction": "notP",
  "overview": "An explicit candidate is the 85-dimensional order polytope of an 81-element chain below the four-element poset a<c, b<c, b<h. The determinant calculation gives ratio K / ratio (simplex 85) = 5376/5375, strictly greater than 1. This is a proof blueprint with an exact witness, not a compiled Lean proof.",
  "lemmas": [
    {
      "name": "brightness_gram_volume",
      "lean_statement": "open scoped BigOperators in\ntheorem brightness_gram_volume {d : ℕ} (hd : 2 ≤ d) {ι : Type*} [Fintype ι] [DecidableEq ι]\n    (K : Set (E d)) (B : Matrix ι (Fin d) ℝ) (w : ι → ℝ)\n    (hw : ∀ e, 0 ≤ w e)\n    (hm : ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1)\n    (hb : ∀ u : E d, ‖u‖ = 1 → 2 * ((d - 1).factorial : ℝ) * projectionVolume K u = ∑ e, w e * |∑ j : Fin d, B e j * u j|) :\n    bodyVolume (projectionBody K) * ((d - 1).factorial : ℝ) ^ d = (B.transpose * Matrix.diagonal w * B).det",
      "informal_proof": "The brightness hypothesis identifies the support function of the projection body with that of the sum of centered segments having full displacement vectors w(e) B(e,·)/(d−1)!. Separation gives equality of the sets. The volume of a sum of segments is the sum of absolute full-size generator determinants over d-element subsets: induct on the segments using Fubini, since adding [0,v] increases volume by ‖v‖ times the intrinsic volume of the orthogonal projection. After multiplying by ((d−1)!)^d each summand is the product of its weights times an absolute minor of B. By hm the absolute minor equals its square, so Cauchy–Binet gives the stated determinant.",
      "hardest": false
    },
    {
      "name": "simplex_ratio",
      "lean_statement": "theorem simplex_ratio (d : ℕ) (hd : 2 ≤ d) :\n    ratio (simplex d) = ((d : ℝ) + 1) * (d.factorial : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ^ d",
      "informal_proof": "The simplex has volume 1/d!. Its facet area vectors, multiplied by (d−1)! and taken up to sign, are the coordinate vectors and the all-ones vector. Twice the projection volume is the sum of the absolute inner products with the facet area vectors: the front facets and the back facets each project onto the projection once off the projected ridges. Apply brightness_gram_volume with all weights one. The full minors are zero or signed units, and the Gram matrix is the identity plus the all-ones matrix, of determinant d+1.",
      "hardest": false
    },
    {
      "name": "reduced_incidence_minors",
      "lean_statement": "theorem reduced_incidence_minors {d : ℕ} {ι : Type*} (s t : ι → ℕ) :\n    let B : Matrix ι (Fin d) ℝ := fun e j => (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)\n    ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1",
      "informal_proof": "Induct on the size of a square matrix in which each row has at most one +1 and at most one −1 and all other entries vanish. The empty determinant is one. A zero row gives zero; a row with one nonzero entry permits cofactor expansion. Otherwise every row sums to zero, so the all-ones vector is in the kernel. The indicated row selections satisfy this condition, even with repeated rows.",
      "hardest": false
    },
    {
      "name": "chainN_gram",
      "lean_statement": "open Matrix in\ntheorem chainN_gram :\n    let s : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val) ![81, 81, 82, 83, 83, 84, 85]\n    let t : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val + 1) ![82, 83, 84, 84, 85, 0, 0]\n    let w : (Fin 81 ⊕ Fin 7) → ℝ := Sum.elim (fun _ => 5) ![2, 3, 2, 1, 2, 3, 2]\n    let B : Matrix (Fin 81 ⊕ Fin 7) (Fin 85) ℝ := fun e j => (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)\n    (B.transpose * Matrix.diagonal w * B).det = 53760 * (5 : ℝ) ^ 80",
      "informal_proof": "Cauchy–Binet gives the weighted spanning-tree sum: a selected cycle gives dependent incidence rows, and a tree gives determinant ±1 by leaf expansion. Let H be the seven-edge graph without the long path. Between vertices 83 and 84 it has three internally disjoint paths of weights (1), (3,2,2), (2,2,3). A tree deletes one edge from each of two distinct paths. The edge-weight product is 144, so τ(H)=144·(2·4/3+(4/3)^2)=640. Identifying vertices 0 and 81 instead gives τ=384: in the reduced Laplacian eliminate vertices 82 and 85, with pivots 4 and 4; the remaining two-by-two matrix has diagonal 5 and off-diagonal −1. A tree of the full graph either uses the entire long path, identifying its ends for purposes of choosing the other edges, or omits exactly one of its 81 edges and uses a tree of H. Thus the determinant is 5^81·384 + 81·5^80·640 = 53760·5^80.",
      "hardest": false
    },
    {
      "name": "chainN_geometry",
      "lean_statement": "open Matrix in\nopen scoped BigOperators in\ntheorem chainN_geometry :\n    let s : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val) ![81, 81, 82, 83, 83, 84, 85]\n    let t : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val + 1) ![82, 83, 84, 84, 85, 0, 0]\n    let w : (Fin 81 ⊕ Fin 7) → ℝ := Sum.elim (fun _ => 5) ![2, 3, 2, 1, 2, 3, 2]\n    let B : Matrix (Fin 81 ⊕ Fin 7) (Fin 85) ℝ := fun e j => (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)\n    ∃ K : Set (E 85), IsConvexBody K ∧ bodyVolume K = 5 / (Nat.factorial 85 : ℝ) ∧\n      ∀ u : E 85, ‖u‖ = 1 → 2 * (Nat.factorial 84 : ℝ) * projectionVolume K u = ∑ e, w e * |∑ j : Fin 85, B e j * u j|",
      "informal_proof": "Number coordinates 1 through 85 and call the last four a,b,c,h. In the unit cube impose x₁≤⋯≤x₈₁, x₈₁≤a,b, a≤c, b≤c,h. This is compact and convex, and a strictly increasing point in the open cube certifies interior. Sorting the coordinates triangulates K into exactly five simplices: after the fixed prefix their words are abch, abhc, bach, bahc, bhac. Each has volume 1/85!, and their interiors are disjoint. For a boundary constraint e, count words in which its endpoints are consecutive, counting adjacency to the initial 0 or final 1 for endpoint constraints. Every prefix edge occurs five times; the seven remaining counts in the displayed order are 2,3,2,1,2,3,2. Each occurrence supplies a facet simplex of area ‖B(e,·)‖/84!: the opposite chamber vertex is at height 1/‖B(e,·)‖, since its constraint slack is exactly one. These pieces tile the corresponding boundary facet up to null sets. Orthogonal projection multiplies each piece's area by the absolute inner product of its unit normal with u. Summing counts the projection twice, once from each side; projected ridges and edge-on facets have zero 84-dimensional measure. This gives hb for every unit u, not just generic directions.",
      "hardest": true
    },
    {
      "name": "answer_notP",
      "lean_statement": "theorem answer_notP : ¬ P",
      "informal_proof": "Take K from chainN_geometry. Apply brightness_gram_volume using reduced_incidence_minors and the nonnegative displayed weights, then substitute chainN_gram. This gives bodyVolume (projectionBody K) = 53760·5^80/(84!)^85. Using bodyVolume K = 5/85! and simplex_ratio, the strict violation reduces after clearing positive factors to 86·5^84 < 53760·5^80. Cancel 5^80: the left coefficient is 86·625 = 53750 < 53760. This contradicts P at d=85 and K.",
      "hardest": false
    }
  ]
}
