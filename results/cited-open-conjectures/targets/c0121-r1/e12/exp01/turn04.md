```python
from math import comb, factorial
from fractions import Fraction

def tally(a,b,c,d):
    D,N = a+b+c+d,a+b
    def support(A,B,S):
        k1 = D-S-A-B
        if min(A,B,S,k1,d-k1) < 0:
            return 1,0
        i,j = max(0,a-A),max(0,b-B)
        return (i,N-j) if i+j <= S else (1,0)

    # Linear parts of the inverse map, in seed order x2,x3,L,y,R,x7,x8,x9.
    def step(alpha):
        e2,e3,q,r,v,e7,e8,e9 = alpha
        A,B,S,s2,s7,s8,s9 = -e3,-e7-e9,r,-e2,-e7,-e8,-e9
        k1 = -A-B-S
        k2 = s2-k1
        u = B+s2-q
        j = u-v-S
        return (A,B,S,u), (k2,A-k2), (j,s7-j,s8-s7+j,s9-s8+s7-j)
    steps = []
    for axis in range(8):
        (da,db,ds,du),left,tail = step([int(x==axis) for x in range(8)])
        steps.append((da,db,ds,du,sum(max(-z,0) for z in left),
                      sum(max(-z,0) for z in tail),sum(map(abs,left)),sum(map(abs,tail))))

    tails = [comb(i+3,3) for i in range(D+1)]
    def multiplicity(A,B):
        return (A+1)*tails[B] if min(A,B)>=0 else 0
    points = 0
    edges = [0]*8
    triples = [0]*8
    selected_points = 0
    selected_edges = [0,0]
    selected_triples = [0,0]
    for S in range(D+1):
        for A in range(D-S+1):
            for B in range(max(0,D-d-S-A),D-S-A+1):
                lo,hi = support(A,B,S)
                if lo>hi:
                    continue
                n = (hi-lo+1)*multiplicity(A,B)
                points += n
                selected = N<S<D
                if selected:
                    selected_points += n
                for axis,(da,db,ds,du,al,bl,at,bt) in enumerate(steps):
                    l1,h1 = support(A+da,B+db,S+ds)
                    lm,hm = support(A-da,B-db,S-ds)
                    x,y = max(lo,l1-du),min(hi,h1-du)
                    ne = max(0,y-x+1)*multiplicity(A-al,B-bl)
                    nt = max(0,min(y,hm+du)-max(x,lm+du)+1)*multiplicity(A-at,B-bt)
                    edges[axis] += ne
                    triples[axis] += nt
                    if selected and axis in (2,4):
                        k = (axis-2)//2
                        selected_edges[k] += ne
                        selected_triples[k] += nt

    totals = (points,8*points-sum(edges),sum(triples))
    if (a,b,c,d) in ((2,3,4,1),(3,2,4,2)):
        assert totals == {(2,3,4,1):(61242,353606,31488),
                          (3,2,4,2):(104592,577859,78521)}[a,b,c,d]

    # Reconstruct the full R-row attaining the sharp positive-layer L/R
    # minimum: S=N+1, A=k1=0 and B=D-S. Use the actual signed quotient.
    S,B = N+1,c+d-1
    s7,s9 = B//2,B-B//2
    j,t = s7//2,s9//2
    s8 = s7-j+t
    def fall(x,k):
        return factorial(x)//factorial(x-k) if x>=k else 0
    H = [comb(S,h)*fall(h,a)*fall(B+S-h,b) for h in range(S+1)]
    G = [sum((-1)**i * H[u-i] for i in range(u+1)) for u in range(N+1)]
    assert [i+j for i,j in zip(G+[0],[0]+G)] == H
    scale = Fraction(factorial(c+d)*G[N],factorial(S)*factorial(s7)*factorial(s9))
    assert scale == comb(c+d,b+1)*comb(B,s7)
    line = {-1-i:int(scale)*comb(s7,i)*comb(s9,s8-s7+i)
            for i in range(s7+1) if 0<=s8-s7+i<=s9}
    v = -1-j
    ratio = Fraction(line[v]**2,line[v-1]*line[v+1])
    balanced = Fraction(1)
    for k in (j,s7-j,t,s9-t):
        balanced *= Fraction(k+1,k)
    assert ratio == balanced
    print((a,b,c,d),"full (terms,rows,interiors)",totals,
          "0<r<c+d (terms,L/R rows,L/R interiors)",
          (selected_points,2*selected_points-sum(selected_edges),sum(selected_triples)),
          "sharp interior-layer L/R ratio",ratio,flush=True)
    if a==17:
        print("R certificate (x2,x3,L,y,x7,x8,x9), center v, scale, negative summands:",
              (a+c,0,-S,1,-s7,-s8,-s9),v,int(scale),
              sum(H[N-i]>0 for i in range(1,N+1,2)),flush=True)
    return totals+(2*selected_points-sum(selected_edges),sum(selected_triples))

results = [tally(*p) for m in (2,4,8,16)
           for p in ((m,m+1,2*m,1),(m+1,m,2*m,m))]
print("aggregate (terms,all rows,all interiors,division-layer L/R rows,division-layer L/R interiors)",
      tuple(map(sum,zip(*results))))
```
