```python
from collections import Counter
from functools import lru_cache
from math import gcd, comb, inf

def sweep(p):
    h = 2*p-2
    W = range(2,p-1)

    def families(X,Y,d):
        a,b = X-h,Y-h
        if min(a,b)>=0:
            return
        if max(a,b)<0:
            for r in range(2*p+1,d,p):
                for s in range(1,r):
                    if a*s+b*(r-s)==1-d:
                        yield s,r-s,0,0
            return
        g=gcd(a,b)
        I,J=abs(b)//g,abs(a)//g
        f=p//gcd(p,I+J)
        I,J=I*f,J*f
        R=I+J
        for r in range(1,R+1,p):
            s,rem=divmod(1-d-b*r,a-b)
            u=r-s
            if rem or (not I and s<1) or (not J and u<1):
                continue
            j=max(0,-((r-2*p-1)//R),-((s-1)//I) if I else 0,
                  -((u-1)//J) if J else 0)
            yield s+j*I,u+j*J,I,J

    def pairs_needed(K,s,u,A,B,F,H):
        # A>=B and F>=H. A zero-residue axis supplies pairs, optionally
        # preceded by one p-block. Choose the b cheapest losses of pairs.
        c1=max(0,p+B-A)
        c2=max(0,p+H-F)
        n1=s if A>=p else 0
        n2=u if F>=p else 0
        if c2<c1:
            c1,c2,n1,n2=c2,c1,n2,n1
        limit=min(K//p,n1+n2)
        best_b=min(limit,(n1 if 2*c1<p else 0)+(n2 if 2*c2<p else 0))
        bs=(best_b,) if (K-best_b)%2==0 else (best_b-1,best_b+1)
        need=inf
        for b in bs:
            if 0<=b<=limit:
                cost=min(b,n1)*c1+max(0,b-n1)*c2
                need=min(need,max(0,(K-b*p)//2+cost-s*B-u*H))
        return need

    @lru_cache(None)
    def lengths(A,B,z):
        return sorted({a+b for a in range(A+1) for b in range(B+1)
                       if (a-b)%p==z})

    @lru_cache(36000)
    def fold(A,B,z,n):
        bits=1
        for _ in range(n):
            new=0
            for j in lengths(A,B,z):
                new |= bits<<j
            bits=new
            if not bits:
                break
        return bits

    def hit(A,B,F,H,s,u,z,w,K):
        x=fold(A,B,(-z)%p,s)
        y=fold(F,H,(F-H+w*z)%p,u)  # lengths of the complement in class 2
        shift=K-u*(F+H)
        return bool(x & (y<<shift if shift>=0 else y>>-shift))

    @lru_cache(None)
    def nonzero(C,E):
        return sorted(((a-b,a+b) for a in range(C+1) for b in range(E+1)
                       if (a-b)%p),key=lambda q:(abs(q[0]),q[1]))

    def independent(s,u,w,A,B,F,H,C,E):
        D=(s+u)*(p-1)+1
        ans={}
        for t in range(-E,C+1):
            v=[1]+[0]*D
            for n,P,Q,wt in ((s,A,B,1),(u,F,H,w)):
                coeff=Counter()
                for a in range(P+1):
                    for b in range(Q+1):
                        if (a-b+wt*t)%p==0:
                            coeff[a+b]+=comb(P,a)*comb(Q,b)
                for _ in range(n):
                    out=[0]*(D+1)
                    for j,c in coeff.items():
                        for i in range(D-j+1):
                            out[i+j]+=c*v[i]
                    v=out
            ans[t]=sum(comb(C,a)*comb(E,a-t)*v[D-2*a+t]
                       for a in range(max(t,0),min(C,E+t)+1)
                       if 0<=D-2*a+t<=D)
        assert not any(ans.values())
        print("COUNTEREXAMPLE",dict(p=p,s=s,u=u,w=w,A=A,B=B,F=F,H=H,
              C=C,E=E,D=D,k=D//p,length=2*D-1),ans,flush=True)

    stats=Counter()
    examples=[]
    for X in range(2*h+1):
        for Y in range(2*h+1):
            for d in range(2,2*h+1):
                cs=range(max(0,d-h),min(d,h)+1)
                for s,u,I,J in families(X,Y,d):
                    D=(s+u)*(p-1)+1
                    K=(I+J)*(p-1)
                    prefix="ray" if K else "isolated"
                    for A in range((X+1)//2,min(h,X)+1):
                        B=X-A
                        for F in range((Y+1)//2,min(h,Y)+1):
                            H=Y-F
                            if min(B,H)>=p-1:
                                continue
                            # Orient each axis class. Flipping class 2 sends
                            # w to -w; flipping class 1 exchanges C,E and negates w.
                            mult=(1+(A!=B))*(1+(F!=H))
                            pump0=not K or pairs_needed(K,I,J,A,B,F,H)==0
                            n0=pairs_needed(D,s,u,A,B,F,H)
                            if pump0 and n0==0:
                                stats[prefix+" residue 0"]+=len(cs)*len(W)*mult
                                continue
                            np=pairs_needed(D-p,s,u,A,B,F,H)
                            for C in cs:
                                E=d-C
                                hi,lo=max(C,E),min(C,E)
                                base0=(n0<=lo or (hi>=p and np<=min(hi-p,lo)))
                                if pump0 and base0:
                                    stats[prefix+" residue 0"]+=len(W)*mult
                                    continue
                                for w in W:
                                    base_seen=base0
                                    for t,j in nonzero(C,E):
                                        z=t%p
                                        if hit(A,B,F,H,s,u,z,w,D-j):
                                            base_seen=True
                                            if not K or hit(A,B,F,H,I,J,z,w,K):
                                                stats[prefix+" nonzero"]+=mult
                                                break
                                    else:
                                        if not base_seen:
                                            independent(s,u,w,A,B,F,H,C,E)
                                            return True
                                        stats["open ray"]+=mult
                                        if len(examples)<5:
                                            examples.append((s,u,I,J,w,A,B,F,H,C,E))
    print("ALL RANKS",p,dict(stats),"open examples",examples,flush=True)
    return False

for prime in (5,7,11):
    if sweep(prime):
        break
```
