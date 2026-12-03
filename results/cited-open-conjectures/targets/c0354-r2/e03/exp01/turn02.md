```python
from math import comb

# At a common rectangle point (x,y), a layer (k,a,t) must satisfy
# t >= C=max(p+x,k-y) and a-t <= D=min(x,n-k-q-y).
# Every such layer is contained in L(k,C+D,C): if a <= C+D use
# its C ones, and otherwise use its at most D prefix zeros.
# The containing layer itself admits (x,y), so no optimization is lost.

def rank_table(n):
    B = [[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    T = []
    for k in range(n+1):
        row = [[B[n][k]] * (n-k+1)]
        for c in range(1,k+1):
            vals = [B[n-c][k-c]]
            for d in range(1,n-k+1):
                # Newly admitted sets have exactly c-1 ones in [c+d-1]
                # and a one at coordinate c+d.
                vals.append(vals[-1] + B[c+d-1][c-1]*B[n-c-d][k-c])
            row.append(vals)
        T.append(row)
    return T

def certificate(n,p,q,x,y):
    ranks = []
    for k in range(p+x,n-q-y+1):
        c, d = max(p+x,k-y), min(x,n-k-q-y)
        a = c+d
        w = sum(comb(a,j)*comb(n-a,k-j)
                for j in range(max(c,k-n+a),min(a,k)+1))
        ranks.append((k,a,c,w))
    pairs = []
    for h,(k,a,t,_) in enumerate(ranks):
        for l,b,s,_ in ranks[:h+1]:
            i = max(0,k+l-n,t+s-max(a,b))
            pairs.append((i,n-k-l+i))
    minima = tuple(map(min,zip(*pairs)))
    assert minima[0] >= p and minima[1] >= q
    return sum(v[-1] for v in ranks), minima, ranks

def sweep(limit):
    targets = {(30,2,2):170532508,(32,3,3):410157474,(37,2,5):11451347744}
    triples = keys = rank_terms = off_budget_ties = 0
    tie_examples = []
    for n in range(4,limit+1):
        T = rank_table(n)
        H = {(p,x): sum(comb(p+2*x,i) for i in range(p+x,p+2*x+1))
             for p in range(2,n+1) for x in range((n-p)//2+1)}
        for p in range(2,n//2+1):
            for q in range(p,n-p+1):
                s = n-p-q
                h = s//2
                M = max((1 << (s%2))*H[p,x]*H[q,h-x] for x in range(h+1))
                best = -1
                over = (-1,None)
                outside_tie = None
                for x in range(s+1):
                    u = p+x
                    for y in range(s-x+1):
                        last = n-q-y
                        k1, k2 = u+y, last-x
                        w = 0
                        for k in range(u,last+1):
                            w += T[k][u if k <= k1 else k-y][x if k <= k2 else last-k]
                        if x+y == h:
                            assert w == (1 << (s%2))*H[p,x]*H[q,y]
                        if w > M:
                            wc, mins, ranks = certificate(n,p,q,x,y)
                            assert wc == w
                            print("WIN", (n,p,q), "key", (x,y), "M", M, "weight", wc,
                                  "minima", mins, "(k,a,t,weight)", ranks, flush=True)
                            return
                        best = max(best,w)
                        if x+y > h and w > over[0]:
                            over = (w,(x,y))
                        if x+y != h and w == M:
                            outside_tie = (x,y)
                assert best == M
                triples += 1
                keys += comb(s+2,2)
                rank_terms += comb(s+3,3)
                if outside_tie is not None:
                    off_budget_ties += 1
                    if len(tie_examples) < 5:
                        tie_examples.append(((n,p,q),outside_tie))
                if (n,p,q) in targets:
                    assert best == targets[n,p,q]
                    wc, mn, _ = certificate(n,p,q,*over[1])
                    assert wc == over[0]
                    print("target", (n,p,q), "M", M, "best overlapping key", over[1],
                          "weight", wc, "deficit", M-wc, "minima", mn, flush=True)
        if n%10 == 0:
            print("exhausted through n =",n,"triples",triples,flush=True)
    print("ALL COMPLETE", "n <=",limit,"2 <= p <= q, p+q <= n",
          "triples",triples,"keys",keys,"rank terms",rank_terms,
          "instances tying outside x+y=floor((n-p-q)/2)",off_budget_ties,
          "examples",tie_examples,flush=True)

sweep(80)
```
