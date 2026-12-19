```python
from collections import Counter, defaultdict

# Independent deletion computation, including the boundary parameter n=0.
# (a,b,c,d,h,k) acts on coweight columns by X -> [[a,b],[c,d]] X + (h,k).
def mul(g, f):
    a,b,c,d,h,k = g
    A,B,C,D,H,K = f
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D,
            h+a*H+b*K, k+c*H+d*K)

one = (1,0,0,1,0,0)
s0 = (1,0,-3,-1,0,1)  # reflection in 3a+2b=1
s1 = (-1,0,3,1,0,0)
s2 = (1,1,0,-1,0,0)
w0 = (-1,0,0,-1,0,0)
S = (s0,s1,s2)

def top(n,v):
    return mul(s2,mul((1,0,0,1,-n,-1),mul(w0,v)))

targets = {(n,r):top(n,v) for n in (0,1,7)
           for r,v in ((1,s2),(2,mul(s1,s2)))}
words = {one:()}
front = [one]
while not all(w in words for w in targets.values()):
    nxt = []
    for u in front:
        for i,s in enumerate(S):
            y = mul(u,s)
            if y not in words:
                words[y] = words[u]+(i,)
                nxt.append(y)
    front = nxt

def down(u):
    word = words[u]
    suffix = [one]*(len(word)+1)
    for i in reversed(range(len(word))):
        suffix[i] = mul(S[word[i]],suffix[i+1])
    prefix = one
    result = []
    for i,s in enumerate(word):
        result.append(mul(prefix,suffix[i+1]))
        prefix = mul(prefix,S[s])
    assert len(set(result)) == len(word)
    return result

for (n,r),w in targets.items():
    L = len(words[w])
    assert L == 10*n+11-r
    layers = [{w}]
    up = defaultdict(list)
    for c in range(6):
        nxt = set()
        for u in layers[c]:
            for y in down(u):
                depth = L-len(words[y])
                assert depth > c
                if depth <= 6:
                    up[y].append(u)
                if depth == c+1:
                    nxt.add(y)
        layers.append(nxt)
    q,E,above = {},{},{}
    for c,V in enumerate(layers):
        for x in V:
            q[x] = len(up[x])-c
            assert q[x] >= 0
            E[x] = sum(q[y] for y in up[x])
            above[x] = q[x]>0 or any(above[y] for y in up[x]
                                      if len(words[y])==L-c+1)
        if c in (5,6):
            special = [x for x in V if q[x]==0 and above[x]]
            print("n,trim,c", (n,r,c), "defects", sorted(Counter(q[x] for x in V).items()),
                  "(positive covers, positive noncovers, E):multiplicity",
                  sorted(Counter((sum(q[y]>0 and len(words[y])==L-c+1 for y in up[x]),
                                  sum(q[y]>0 and len(words[y])>L-c+1 for y in up[x]),
                                  E[x]) for x in special).items()))
            for x in special:
                if not E[x]:
                    z=x
                    path=[z]
                    while not q[z]:
                        z=next(y for y in up[z] if above[y] and len(words[y])==len(words[z])+1)
                        path.append(z)
                    print("FAILURE: words (0 affine, 1 short), L, x-to-positive chain, upward degrees",
                          words[w],L,[(words[u],L+q[u]) for u in path],
                          [(words[y],L+q[y]) for y in up[x]])
```
