```python
from itertools import product, combinations

# D: own defect; X: mate of the opposite defect; O: other port.
# (same-side, opposite-side) numbers of potential matching-mediated
# neighbors, before deduplicating them or intersecting with a live set.
ports = {"D": [(0,1)], "X": [(0,2)], "O": [(0,0),(1,0),(0,1)]}
cap = {}
for p in (0,1):  # whether any vertex of the opposite side is live
    for tag in "XDN":
        types = {"X": ["XO","XD"], "D": ["DO"], "N": ["OO","DO"]}[tag]
        # X denotes the unique exceptional edge. D denotes ONE chosen
        # non-X defect edge; the second defect edge may be unmarked (N).
        cap[tag,p] = max(s+t+p*(u+v) for ab in types
                         for s,u in ports[ab[0]] for t,v in ports[ab[1]])
print("matching-neighbor caps (opposite side empty, occupied):",
      {t:(cap[t,0],cap[t,1]) for t in "XDN"})

# On an odd cycle the cyclic gaps between strong edges are 1,2,...,2.
# There is only one gap of 1, so two consecutive gaps cannot sum to <=2.
# The two cyclic neighbors coincide only for the triangle.
for length in range(3,152,2):
    R = list(range(0,length,2))
    base = {(i,j) for i,j in combinations(R,2) if min(j-i,length-j+i)<=2}
    assert base == {tuple(sorted((i,R[(k+1)%len(R)]))) for k,i in enumerate(R)}
print("cycle-only conflict formula checked directly for odd lengths 3..151")

# Test all cyclic 0/1 words, at ALL lengths, by reachability. Start with
# the unique X, place a distinguished D anywhere else, and give every
# live bit its maximum possible number of matching-mediated neighbors.
# This is a relaxation: UNSAT excludes every realizable partial matching.
def accepts(tag, bit, num_live_cycle_neighbors, p):
    return not bit or num_live_cycle_neighbors + cap[tag,p] >= 4

def mask(*bits):
    return sum(1<<b for b in set(bits))  # 1 empty, 2 full, 3 mixed

def start_states():
    return {(x,y,x,y,t,t=="D",mask(x,y))
            for x,y in product(range(2),repeat=2) for t in "ND"}

def advance(states,p):
    out = set()
    for x,first,left,cur,t,used,seen in states:
        for y in range(2):
            if not accepts(t,cur,left+y,p):
                continue
            for nt in ("N",) if used else ("N","D"):
                out.add((x,first,cur,y,nt,used or nt=="D",seen|(1<<y)))
    return frozenset(out)

def finish(states,p):
    return {seen for x,first,left,cur,t,used,seen in states
            if used and accepts(t,cur,left+x,p) and accepts("X",x,cur+first,p)}

def two(p):  # triangle: the single cyclic neighbor must not be counted twice
    return {mask(x,y) for x,y in product(range(2),repeat=2)
            if accepts("X",x,y,p) and accepts("D",y,x,p)}

def brute(r,p):
    adj = [{(i-1)%r,(i+1)%r} for i in range(r)]
    return {mask(*bits) for bits in product(range(2),repeat=r) for d in range(1,r)
            if all(accepts("X" if i==0 else "D" if i==d else "N", bit,
                           sum(bits[j] for j in adj[i]),p)
                   for i,bit in enumerate(bits))}

def all_lengths(p):
    answers = {2: two(p)}
    states = advance(start_states(),p)
    r = 3
    visited = {}
    while states not in visited:
        visited[states] = r
        answers[r] = finish(states,p)
        print("opposite occupied",p,"strong count",r,
              "reachable states",len(states),"admitted masks",sorted(answers[r]))
        states = advance(states,p)
        r += 1
    begin = visited[states]
    period = r-begin
    print("opposite occupied",p,"triangle masks",sorted(answers[2]),
          "exact state-set recurrence: length",r,"equals",begin,"period",period)
    def answer(k):
        return answers[k if k<begin else begin+(k-begin)%period]
    for k in range(2,11):
        assert answer(k)==brute(k,p)
    assert period==1
    return answer, begin

results = {p:all_lengths(p) for p in (0,1)}
cut = max(b for _,b in results.values())
pairs = set()
for r,s in product(range(2,cut+1),repeat=2):
    possible = {(i,j) for i,j in product((1,2,3),repeat=2)
                if i in results[int(j!=1)][0](r) and j in results[int(i!=1)][0](s)}
    assert possible <= {(1,1),(2,2)}
    if r==2 or s==2:
        assert possible=={(1,1)}
    pairs |= possible
print("all-length coupled masks (1 empty, 2 full, 3 mixed):",sorted(pairs))

# Each side has exactly one X: the opposite defect's mate is not a
# defect, so it is on exactly one remaining edge. Sum the local caps.
for r in range(2,101):
    base_degree = min(2,r-1)
    side_bound = r*base_degree + cap["X",1] + (r-1)*cap["N",1]
    assert side_bound == 4*r+1-2*(r==2)
print("symbolic 2|E| bound: 4n+2-2t, t = number of triangle sides; "
      "no nonempty proper minimum-degree-four subset at any length")
```
