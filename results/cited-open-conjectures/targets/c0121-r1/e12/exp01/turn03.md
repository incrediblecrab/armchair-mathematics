```python
from math import comb, factorial, gcd
from fractions import Fraction

def scan(a,b,c,d):
    N,D = a+b,a+b+c+d
    F = [factorial(i) for i in range(D+1)]
    C = [[comb(i,j) for j in range(i+1)] for i in range(D+1)]
    def falling(x,k):
        return F[x]//F[x-k] if x >= k else 0
    fa = [falling(i,a) for i in range(D+1)]
    fb = [falling(i,b) for i in range(D+1)]

    # Compressed coefficient W(A,B,S,u). The actual Laurent coefficient is
    # W / (D! k2! k3! k6! k7! k8! k9!). Here A=k2+k3, B=k6+k7+k8+k9,
    # S=k4+k5=N+r, k1=D-A-B-S. All six remaining k's are affine in
    # the flipped exponents; reciprocal factorials with zero extension are LC.
    # The only nonconstant projected coordinate steps, up to sign, are
    # u, A, S, and (B,u) -> (B+1,u+1).
    dirs = ("u","A","S","B+u")
    count = [0]*4
    fails = [0]*4
    first = [None]*4
    best = [None]*4
    loc = [None]*4
    def compare(i,X,Y,Z,A,B,S,offset):
        for j,(x,y,z) in enumerate(zip(X,Y,Z),offset):
            if not (x and z):
                continue
            assert y > 0
            count[i] += 1
            lhs,rhs = y*y,x*z
            if lhs < rhs:
                fails[i] += 1
                if first[i] is None:
                    g = gcd(gcd(x,y),z)
                    first[i] = ((A,B,S,j),(x//g,y//g,z//g))
            if best[i] is None or lhs*best[i].denominator < rhs*best[i].numerator:
                best[i] = Fraction(lhs,rhs)
                loc[i] = (A,B,S,j)

    pp,prev = {},{}
    planes = nz = 0
    for S in range(D+1):
        curr = {}
        for A in range(D-S+1):
            for B in range(max(0,D-d-S-A),D-S-A+1):
                k1 = D-S-A-B
                # Exact positive formula for support: pick i items from the
                # left marked slots and l from the right, with i+l <= S,
                # a-i <= A, b-l <= B, i <= u, l <= N-u.
                il = max(0,a-A)
                jl = max(0,b-B)
                if il+jl > S:
                    continue
                H = [C[S][h]*fa[A+h]*fb[B+S-h] for h in range(S+1)]
                G = H
                for _ in range(max(0,S-N)):
                    new = [G[0]]
                    for x in G[1:-1]:
                        new.append(x-new[-1])
                    assert new[-1] == G[-1]
                    G = new
                for _ in range(max(0,N-S)):
                    G = [x+y for x,y in zip(G+[0],[0]+G)]
                assert len(G) == N+1
                assert all(g>0 if il<=u<=N-jl else g==0 for u,g in enumerate(G))
                scale = (F[D]//F[S])*(F[d]//F[k1])*falling(c+d-k1,c)
                V = [g*scale for g in G]
                planes += 1
                nz += N+1-il-jl
                curr[A,B] = V
                compare(0,V,V[1:],V[2:],A,B,S,1)
                if (A-2,B) in curr:
                    assert (A-1,B) in curr
                    compare(1,curr[A-2,B],curr[A-1,B],V,A-1,B,S,0)
                if (A,B) in pp:
                    assert (A,B) in prev
                    compare(2,pp[A,B],prev[A,B],V,A,B,S-1,0)
                if (A,B-2) in curr:
                    assert (A,B-1) in curr
                    compare(3,curr[A,B-2],curr[A,B-1][1:],V[2:],A,B-1,S,1)
        pp,prev = prev,curr
    print("powers",(a,b,c,d),"positive compressed planes",planes,
          "positive compressed entries",nz,flush=True)
    for i,name in enumerate(dirs):
        print(name,"positive-endpoint triples",count[i],"deficits",fails[i],
              "min ratio",best[i],"center (A,B,S,u)",loc[i],"first deficit",first[i],
              flush=True)

for m in (2,4,8,16):
    scan(m,m+1,2*m,1)
    scan(m+1,m,2*m,m)
```
