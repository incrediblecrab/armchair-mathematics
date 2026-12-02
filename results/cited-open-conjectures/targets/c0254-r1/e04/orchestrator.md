{
  "action": "deepen",
  "reason": "Search the order-17 rooted arms. All smaller arms contain L or R, which guarantees a quasi-bisection at a three-arm hub. A new arm profile could break that guarantee, and two exact feasibility tests suffice to find every such profile.",
  "hypothesis": {
    "idea": "An order-17 arm containing neither L nor R can exclude all three target imbalances when joined at a hub with two suitable arms.",
    "why": "Fix a black parent and a white port. The arm contains L iff it attains weight −1. It contains R iff it attains +1 with both internal port neighbors black: reversing that coloring gives the required same-port weight −1, and reversing any such same-port witness gives the stated +1 witness.",
    "compute": "Enumerate connected simple graphs with degree sequence (2,3,…,3) on 17 vertices, including ports in triangles. For arms failing both tests, compute the full opposite- and same-port weight sets. Test all triples with repetition from those profiles plus L and R. A black hub fails exactly when no arm weights sum to −3, −1 or 1 with at most one same-color port. For any failure, retain the assembled edge list and independently certify that no coloring attains D=−2, 0 or 2 under the monochromatic-component bound."
  }
}
