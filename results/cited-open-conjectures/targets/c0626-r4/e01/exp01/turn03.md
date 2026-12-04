```python
from math import comb

# At q=4, split on whether any mark has even binary weight. If it does,
# pin one such mark at (0,0). The binary affine map
# x -> x + (1 + parity(x))*v fixes the core and sends that mark to 0.
# The height maps a -> 1-a and a -> a+2*(1+parity(x)) preserve the core
# and can take any height of that even mark to 0.
def base(r, n, mixed):
    T = 12
    def safe(l, a, v):
        w = v.bit_count()
        b = T-l-w
        return not (b >= 0 and b%2 == 0 and b//2 <= r-w
                    and (-a-b//2)%4 <= w)
    ok = [[[safe(l,a,v) for v in range(1<<r)] for a in range(4)]
          for l in range(n+1)]
    C = [(a,v) for a in range(4) for v in range(1<<r)
         if (mixed or v.bit_count()%2) and ok[1][a][v]]
    I = [(0,0,0)]
    P = []
    if mixed:
        C = [(a,v) for a,v in C if ok[2][a][v]]
        I.append((1,0,0))
        P = [(0,0)]
    nodes = [0]*(n+1)
    longest = []
    def walk(C, I, P, cuts):
        nonlocal longest
        nodes[len(P)] += 1
        if len(P)>len(longest):
            longest=P
        if len(P)==n:
            return
        for i,(a,v) in enumerate(C):
            # In a lexicographically minimal sorted list of marks, choose
            # lowest bits first within adjacent indistinguishable rows.
            if (v>>1)&~v&~cuts:
                continue
            plus=[(l+1,(b+a)%4,u^v) for l,b,u in I]
            nc=[(b,u) for b,u in C[i:] if all(ok[l+1][(b+c)%4][u^z]
                                                for l,c,z in plus)]
            walk(nc, I+plus, P+[(v,a)], cuts|(v^(v>>1)))
    walk(C,I,P,0)
    print("r",r,"pinned-even" if mixed else "all-odd",
          "prefix counts",nodes,"longest (v,a)",longest,flush=True)
for r,n in [(8,7),(7,8)]:
    for mixed in (True,False):
        base(r,n,mixed)

# Independently count indexed subsequences for the six-mark control and
# for its analogue at q=8, before and after each possible zero-vector append.
def zero_vector_count(q, extras):
    r,T=2*q,3*q
    dp={(0,0):1}
    for a in extras:
        nxt=dp.copy()
        for (l,b),v in dp.items():
            k=(l+1,(b+a)%q)
            nxt[k]=nxt.get(k,0)+v
        dp=nxt
    return sum(v*comb(r,(T-l)//2) for (l,b),v in dp.items()
               if (T-l)%2==0 and 0<=(T-l)//2<=r and (b+(T-l)//2)%q==0)
for q in (4,8):
    E=[0]*(q-1)+[1]*(q-1)
    print("q",q,"control N_T",zero_vector_count(q,E),
          "N_T appending each (0,a)",[zero_vector_count(q,E+[a]) for a in range(q)])
```
