Verifier confirmed a counterexample.

CONSTRUCTION:
Use vertices 0 through 9 and a=10, b=11, c=12. Take the downward closure of the following complete list of 5-element facets; each character denotes one vertex, and bars separate successive BFS layers: 0127a | 0257a 1237a | 0258a 1367a | 0258b 1367b | 0568b 1368b | 0368b 1568b | 0348b 1569b | 0348c 1569c | 0349c 1459c | 3459c.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The complex is pure and normal of dimension 4 with fd = 1, but the dual distance from 0127a to 3459c is 9, exceeding the Hirsch bound n − d = 13 − 5 = 8.",
  "certificate": "Joining facets whose intersection has four vertices gives 20 dual edges. BFS from 0127a gives these exact distance layers, which also list all 18 facets: 0127a | 0257a 1237a | 0258a 1367a | 0258b 1367b | 0568b 1368b | 0368b 1568b | 0348b 1569b | 0348c 1569c | 0349c 1459c | 3459c. All-pairs BFS gives diameter 9. The downward closure has face counts (1,13,63,101,70,18) by cardinality. For each of these 266 faces, including the empty face, BFS restricted to its containing facets reached all of them, proving normality. For every nonempty face, exhaustive enumeration found that every clique of its link graph is a link face. The empty face has a nonflag link: 013 is absent, while 01, 03 and 13 occur in 0127a, 0368b and 1237a, respectively. Thus fd is exactly 1."
}

