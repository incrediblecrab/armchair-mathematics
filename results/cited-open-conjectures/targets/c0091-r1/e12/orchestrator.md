{
  "action": "deepen",
  "reason": "The subdivided K4 shore is known to exclude four colours against a pentagon, although that join also excludes unrestricted colourings. Keep this restrictive shore and replace the pentagon by a larger cap. A single four-colouring can rule out many replacements exactly.",
  "hypothesis": {
    "idea": "Join the five subdivision vertices of K4 (all edges subdivided except 01) to five marked vertices of a 17-vertex disjoint union of cycles. Complete the other 12 vertices by a perfect matching M. Some connected simple completion may retain the four-colour obstruction while admitting an unrestricted colouring.",
    "why": "Fix the cycles, marks and port order. Given a four-colouring f of one completion, let A_f contain every legal matching edge uv for which f(u) differs from f(v) and each endpoint sees exactly two colours on its two cycle neighbours and its proposed mate. Then f certifies every completion with M contained in A_f: no other neighbourhood changes.",
    "compute": "Enumerate cycle types, marks and port orders up to symmetry. Search matchings subject to one cut per witness: M must use an edge outside A_f. For each uncovered simple connected completion, solve four-colourability exactly. On a four-failure, immediately branch over used colours plus one fresh colour to test unrestricted feasibility; if that also fails, exclude only that matching. Return a candidate only with its edge list, explicit valid colouring and reproducible exhaustive four-colour rejection."
  }
}
