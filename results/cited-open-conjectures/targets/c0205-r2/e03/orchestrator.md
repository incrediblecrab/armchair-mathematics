{
  "action": "deepen",
  "reason": "The p=0 case is the only gap at k=3, n=11. Fixing the arcs between X and Y leaves only two internal digraphs to complete, and their prescribed degrees can rule out heavy-arc witnesses before solving for either one.",
  "hypothesis": {
    "idea": "Test whether any admissible pair F=X→Y, H=Y→X admits a single strongly 3-connected completion in which every heavy arc is critical.",
    "why": "For e in H to be critical, there must be a partition (A,S,B) with |S|=2 and e the sole A→B arc. Thus e must already be the sole crossing in F∪H. Moreover, each a in A∩X must have room for 3−d_F⁺(a) internal outneighbors in X outside B and distinct from a; each b in B∩Y needs room for 3−d_F⁻(b) internal inneighbors in Y outside A and distinct from b. These are inexpensive necessary tests that cannot discard a counterexample.",
    "compute": "Up to reversal and simultaneous relabeling, enumerate (x,y,|F|,|H|)=(4,7,3,10),(5,6,3,9),(5,6,3,10),(5,6,4,10), with H a forest and both F and H containing a 3-matching. Discard a pair if any heavy arc lacks a surviving witness partition. For each remaining pair, solve jointly for internal arcs satisfying the degree classes, strong connectivity after every two-vertex deletion, and at least one realized witness per heavy arc. For a hit, independently verify the arc list, degree pairs, reachability for every |S|≤2, and one deletion witness per arc. Otherwise report exclusions by tuple."
  }
}
