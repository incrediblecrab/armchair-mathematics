```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import isqrt

def orbit(a, b, c, d):
    return {(a,b,c,d), (c,d,a,b), (b,a,d,c), (d,c,b,a)}

def exhaustive(k):
    rows = [(a,b) for a,b in product(range(k+1), repeat=2) if a or b]
    for (a,b),(c,d) in combinations_with_replacement(rows, 2):
        v = (a,b,c,d)
        if v <= (b,a,d,c) and v <= (d,c,b,a):
            yield v

def targeted(k, U, private):
    reps = set()
    for a,b,c,d in product(U, repeat=4):
        if private:
            a,d = k-a,k-d
        if (a or b) and (c or d):
            reps.add(min(orbit(a,b,c,d)))
    return sorted(reps)

def audit(k, matrices, tag):
    B = 1 << (72 if k <= 24 else 160)
    Q = 1 << (64 if k <= 24 else 128)
    Q2, Q3, den = Q*Q, Q**3, 2*B*B
    scale = 10**24
    # Certify a strict gap > 1/q; isolate exceptions individually.
    q = isqrt(k-1)+1 if tag == "sparse" else k+2

    @lru_cache(None)
    def weight(d):
        return isqrt((B*B)//d)  # floor(B/sqrt(d))

    w0,w1,w2 = map(weight, (k-1,k,k+1))
    dw = w0-2*w1+w2
    ds = w0*w0-2*w1*w1+w2*w2
    A = dw*dw
    assert A > 0

    @lru_cache(None)
    def row(a,b):
        s = a+b
        W = (k-s)*w0+s*w1
        return (max(0,s-k), min(a,b), 2*W*dw-ds,
                W*W-((k-s)*w0*w0+s*w1*w1))

    def argmin(A,L,lo,hi):
        return max(lo, min(hi, (A-L)//(2*A)))

    counted = [0,0]
    exceptions = [0,0]  # bridge, nonbridge (labelled size/overlap profiles)
    closest = [None,None]
    unresolved = hits = 0

    for a,b,c,d in matrices:
        mult = len(orbit(a,b,c,d))
        l,h,L,F = row(a,b)
        j,v,M,G = row(c,d)
        s,r = a+c,b+d
        u11,u22,u12 = (a*a+c*c)*Q3,(b*b+d*d)*Q3,(a*b+c*d)*Q3
        for e in (0,1):
            if not e and not (s and r and (a*c or b*d)):
                continue
            counted[e] += mult*(h-l+1)*(v-j+1)
            f,g = weight(s+e),weight(r+e)
            adj = 2*(w2-w1)*(f+g)
            L1,L2 = L+adj,M+adj
            C = F+G+2*w1*(s*f+r*g)+2*e*f*g

            def Rnum(i,z):
                return C+i*(L1+A*i)+z*(L2+A*z)

            def schur(X,O):
                # Entries of x(k+x)Q^3 S(k-1+x), x=X/Q.
                H = X*(k*Q+X)
                Z = ((k-1)*Q+X)*H
                return (Z-s*X*Q2-u11, Z-r*X*Q2-u22,
                        -(e*H*Q+O*X*Q2+u12))

            def neg(X,O):
                p,y,z = schur(X,O)
                return p < 0 and y < 0 and p*y > z*z

            def separated(N,O):
                # t=k-1+X/Q is strictly below R_lower-1-1/q.
                X = (((N-k*den)*q-den)*Q-1)//(q*den)
                return X > 0 and not neg(X,O)

            # Independent minima give a lower bound for every R.
            # At fixed x, |S12| increases with O and the diagonals are fixed,
            # so failure of negative definiteness at Omin suffices for all O.
            i0,z0 = argmin(A,L1,l,h),argmin(A,L2,j,v)
            if separated(Rnum(i0,z0),l+j):
                continue

            for O in range(l+j,h+v+1):
                lo,hi = max(l,O-v),min(h,O-j)
                i0 = argmin(2*A,L1-L2-2*A*O,lo,hi)
                if separated(Rnum(i0,O-i0),O):
                    continue

                # Only a failed overlap-minimum certificate reaches here.
                # Isolate lambda_2+1-k once for the whole O-slice.
                left,right = 0,Q
                while neg(right,O):
                    right *= 2
                while right-left > 1:
                    mid = (left+right)//2
                    if neg(mid,O):
                        left = mid
                    else:
                        right = mid

                for i in range(lo,hi+1):
                    z = O-i
                    N = Rnum(i,z)
                    if separated(N,O):
                        continue

                    def direct(bump):
                        ws = (w0+bump,w1+bump,w2+bump)
                        ff,gg = f+bump,g+bump
                        T = 2*e*ff*gg
                        for aa,bb,ii in ((a,b,i),(c,d,z)):
                            ns = (k-aa-bb+ii, aa+bb-2*ii, ii)
                            W = sum(n*w for n,w in zip(ns,ws))
                            T += W*W-sum(n*w*w for n,w in zip(ns,ws))
                            T += 2*((aa-ii)*ws[1]+ii*ws[2])*ff
                            T += 2*((bb-ii)*ws[1]+ii*ws[2])*gg
                        return T

                    assert direct(0) == N
                    upper = direct(1)
                    # Outward-rounded interval for scale*(R-lambda_2-1).
                    bot = ((N-k*den)*Q-right*den)*scale//(den*Q)
                    top = -(-((upper-k*den)*Q-left*den)*scale//(den*Q))
                    bridge = ((e == 1 and (a,b,c,d) == (0,k,k,0))
                              or (e == 0 and (a,b,c,d) == (0,k,k,1)))
                    typ = 0 if bridge else 1
                    exceptions[typ] += mult
                    rec = (bot,top,(a,b,c,d,i,z,e))
                    if closest[typ] is None or rec < closest[typ]:
                        closest[typ] = rec
                    if bot <= 0:
                        X = max(1,-(-((upper-k*den)*Q)//den))
                        if neg(X,O):
                            hits += mult
                            print("HIT",k,rec[2],"t_num_den",((k-1)*Q+X,Q),
                                  "R_upper_num_den",(upper,den),
                                  "scaled_S11_S22_S12",schur(X,O),flush=True)
                        else:
                            unresolved += mult
                            print("SIGN UNRESOLVED",k,rec,flush=True)

    print(k,tag,"profiles(e=0,1)",counted,"strict cutoff",f"1/{q}",
          "exceptions(bridge,other)",exceptions,
          "lowest exceptional intervals / 10^24 and (a,b,c,d,o1,o2,e)",closest,
          "hits",hits,"unresolved",unresolved,flush=True)

for k in range(2,25):
    audit(k,exhaustive(k),"exhaustive")

for k in (32,64,256,1024,4096,65536,2**20,2**30):
    U = sorted(set(range(5)) | {8,isqrt(isqrt(k)),isqrt(k),2*isqrt(k)})
    print("target grid",k,U,flush=True)
    for private in (False,True):
        audit(k,targeted(k,U,private),"private" if private else "sparse")
```
