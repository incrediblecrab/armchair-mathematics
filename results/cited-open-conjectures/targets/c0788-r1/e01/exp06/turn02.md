```python
from itertools import combinations, product
from functools import lru_cache
from math import comb

def four(m):
    n = 3*m
    B = (m+1)//2
    # Quotient by <(3,0)>: encode (a mod 3, y mod n) by a+3*y.
    neg = [(-i % 3) + 3*(-(i//3) % n) for i in range(3*n)]
    Q = [i for i in range(1,3*n) if i < neg[i]]
    labels = range(len(Q))
    powers = [[((s*(q%3))%3, (s*(q//3))%n) for s in range(-m,m+1)] for q in Q]

    @lru_cache(None)
    def pair(i, A, j, D):
        mask = [0,0]
        for s in range(-A,A+1):
            a,y = powers[i][m+s]
            for t in range(-D,D+1):
                b,z = powers[j][m+t]
                mask[(s+t)&1] |= 1 << ((a+b)%3 + 3*((y+z)%n))
        return mask

    def match(M,N):
        # Both masks are negation-invariant.
        return (M[0] & N[1]) or (M[1] & N[0])

    lengths = [L for L in product(range(B,m+1),repeat=4) if sum(L)==n]
    # The interval for a net count loses its width only near saturation.
    # Check the precise lower bounds used in the fast quotient test.
    for L in range(B,m+1):
        for s in range(-L,L+1):
            K=L+s
            width=(L-1)*K-2*((K-1)**2//4)
            assert width >= (0 if abs(s)==L else L-1 if abs(s)==L-1 else m-1)

    base = {(i,j):pair(i,B,j,B) for i,j in combinations(labels,2)}
    # Odd subrelations in any two labels already settle the quadruple.
    nbr = [set(j for j in range(i+1,len(Q)) if not (base[i,j][1]&1)) for i in labels]
    base_miss = actual_checks = only_extreme = lifts = 0

    def direct(P):
        A=P+[((-x)%n,(-y)%n) for x,y in P[1:]]
        assert len(set(A))==2*n-1
        D=[set() for _ in range(n+1)]
        D[0].add((0,0))
        for j,(x,y) in enumerate(A,1):
            for k in range(min(n,j),0,-1):
                D[k].update(((u+x)%n,(v+y)%n) for u,v in D[k-1])
        assert (0,0) not in D[n]
        print("COUNTEREXAMPLE n",n,"A",A,"|Sigma_n|",len(D[n]),"origin absent",flush=True)

    for i in labels:
        for j in nbr[i]:
            M = base[i,j]
            tail = nbr[i] & nbr[j]
            for k in tail:
                for h in tail & nbr[k]:
                    if match(M,base[k,h]):
                        continue
                    base_miss += 1
                    I=(i,j,k,h)
                    for L in lengths:
                        actual_checks += 1
                        # Odd sum implies total slack n-sum |s_i| is even.
                        # If one count is unsaturated there is slack >=2:
                        # one interval or the sum of two spans every residue of C_m.
                        def reaches(T):
                            return match(pair(i,T[0],j,T[1]),pair(k,T[2],h,T[3]))
                        if any(reaches(tuple(a-(d==b) for d,a in enumerate(L))) for b in range(4)):
                            continue
                        only_extreme += 1
                        ends=[]
                        for e in product((-1,1),repeat=4):
                            if (sum(u*l*(Q[v]%3) for u,l,v in zip(e,L,I))%3==0 and
                                sum(u*l*(Q[v]//3) for u,l,v in zip(e,L,I))%n==0):
                                ends.append(e)
                        for Z in product(range(m),repeat=4):
                            lifts += 1
                            xs=[l*(Q[v]%3+3*z)+3*l*(l-1)//2 for v,l,z in zip(I,L,Z)]
                            if not any(sum(u*x for u,x in zip(e,xs))%n==0 for e in ends):
                                P=[((Q[v]%3+3*(z+t))%n,Q[v]//3)
                                   for v,l,z in zip(I,L,Z) for t in range(l)]
                                direct(P)
                                return True
    print("n",n,"quotient quadruples",comb(len(Q),4),"ordered length assignments per quadruple",len(lengths),
          "no odd relation at common bound",base_miss,"length-specific checks",actual_checks,
          "no unsaturated relation",only_extreme,"individual lifts checked",lifts,flush=True)
    return False

for m in range(3,28,2):
    if four(m):
        break
```
