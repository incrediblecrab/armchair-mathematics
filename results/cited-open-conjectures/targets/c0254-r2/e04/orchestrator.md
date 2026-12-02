{
  "action": "deepen",
  "reason": "The F-only rooted theta shows that parallel paths can eliminate M even though decorated cycles always retain it. Composing two-terminal pieces tests whether several such constraints can eliminate F as well, reaching larger kernels without enumerating every decoration of each kernel.",
  "hypothesis": {
    "idea": "A network built by repeated series and parallel composition may have a missing-both branch table when its two terminals are joined to a new degree-2 root.",
    "why": "This family contains the known F-only theta: take two parallel paths, each with one A-decorated internal vertex, and cap their ends with the root. Reproducing its exact table ({−1},∅) gives a check before testing nested compositions.",
    "compute": "Use ordered two-terminal pieces with one dangling edge at each end. Seed with single A- or B-decorated vertices and small cubic graphs with one edge cut, including Petersen. For every choice of terminal colors and external-neighbor colors, store all attainable D; checking legality with both external colors handles coincident terminals exactly. Compose in series by joining one pair of ends, or in parallel by adding two new end vertices, each adjacent to the corresponding end of both operands. Enumerate by increasing order, retaining a reconstructible representative per exact signature and terminal coincidence/adjacency type. Test every simple direct closure for exclusion of D=0,2 and every simple root cap for absence of M and F. For a missing-both cap, test bridge and hub assemblies using full tables; report a counterexample only after independently excluding both black counts on the reconstructed cubic graph."
  }
}
