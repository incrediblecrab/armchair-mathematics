```python
from math import factorial

def experiment(p, Q):
    s = (p-1)//2
    G = s*Q
    neg = -10**8
    v = [0]*(2*G+Q+1)
    for i in range(p,len(v),p):
        v[i] = 1 + v[i//p]
    f = [0]
    for i in range(1,G+1):
        f.append(f[-1]+v[i])
    mink = [h//s + f[h//s] for h in range(G+1)]
    blank = lambda: [neg]*(G+1)

    # C: connected H after removing exp(z X^3/24).
    # F: connected H before removing the exponential.
    # U: uniform bound for an arbitrary fixed output forest after summing
    # all rankings and allocations, with no final exponential.
    C = [[0]+[neg]*G]
    F = [f.copy()]
    U = [C[0].copy()]

    def maxconv(A,B,out):
        for i,x in enumerate(A):
            if x == neg:
                continue
            for j in range(G-i+1):
                y = B[j]
                if y != neg and x+y>out[i+j]:
                    out[i+j] = x+y

    frob = {0}
    power = p
    while (power-1)//2 <= G:
        frob.add((power-1)//2)
        power *= p

    def final_block(m):
        # A final p-step block stratified by its entire k-word: if the
        # word is constant with 2k+1 a p-power, gain one p on summation.
        # Singleton output clusters do not enter the calculation.
        start = m-p
        pure = {k:blank() for k in frob if p*k<=G}
        mixed = blank()
        for h,x in enumerate(U[start]):
            if x==neg:
                continue
            for k in range(G-h+1):
                b = pure[k] if k in pure else mixed
                z = h+k
                b[z] = max(b[z],x+f[k]+v[start+1+2*z])
        for r in range(2,p+1):
            impure = blank()
            maxconv(mixed,f,impure)
            updated = {}
            for a,row in pure.items():
                dest = blank()
                for h,x in enumerate(row):
                    if x==neg:
                        continue
                    for k in range(G-h+1):
                        z = h+k
                        b = dest if k==a else impure
                        if x+f[k]>b[z]:
                            b[z] = x+f[k]
                updated[a] = dest
            pure, mixed = updated, impure
            for row in [mixed,*pure.values()]:
                for z in range(G+1):
                    if row[z]!=neg:
                        row[z] += v[start+r+2*z]
        return [max(mixed[h],*(row[h]-1 for row in pure.values())) for h in range(G+1)]

    for m in range(1,Q+1):
        # Unrank the prefix before a cut. Independent components integrate
        # to a product by shuffling their orders; the remaining prefix
        # denominator at step j is still j+2*(total genus used).
        rank = blank()
        maxconv(U[m-1],f,rank)
        rank = [x+v[m+2*h] for h,x in enumerate(rank)]
        if m>=p:
            rank = list(map(min,rank,final_block(m)))

        splitC, splitF, disconnected = blank(),blank(),blank()
        for a in range((m-1)//2+1):
            maxconv(C[a],C[m-1-a],splitC)
            maxconv(F[a],F[m-1-a],splitF)
        for a in range(1,m):
            maxconv(C[a],U[m-a],disconnected)

        unrank = blank()
        maxconv(splitC,f,unrank)
        c,b = blank(),blank()
        for h in range(G+1):
            L = 2*h+m
            c[h] = min(rank[h],mink[h],unrank[h]+v[L])
            b[h] = min(mink[h],max(splitF[h],b[h-1] if h else neg)+v[L])
            # Transfer either bound across the exponential: k=0 has unit
            # coefficient and k>0 only uses lower genera at the same m.
            ct = max((c[h-k]+f[k] for k in range(1,h+1)),default=neg)
            bt = max((b[h-k]+f[k] for k in range(1,h+1)),default=neg)
            c[h],b[h] = min(c[h],max(b[h],bt)),min(b[h],max(c[h],ct))
        C.append(c)
        F.append(b)
        U.append([min(rank[h],max(c[h],disconnected[h])) for h in range(G+1)])

    print("p =",p,"; q : upper bound at m=q ; all m<=q not ruled out",flush=True)
    for q in range(p,Q+1):
        h = s*q
        remaining = [(m,F[m][h]-q) for m in range(q+1) if F[m][h]>q]
        assert all(e<=f[q] for _,e in remaining)
        if q<2*p:
            assert not remaining
        print(q,":",F[q][h],";",remaining,flush=True)

experiment(5,25)
experiment(7,49)
```
