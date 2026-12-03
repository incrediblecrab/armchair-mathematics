```python
from collections import Counter
from functools import cache, lru_cache
from math import gcd, comb

def test_all_ranks(p):
    h = 2*p-2
    ws = range(2, p-1)

    @cache
    def families(X, Y, d):
        # s*(X-h) + u*(Y-h) = 1-d, s,u positive, s+u=mp+1, m>=2.
        a, b = X-h, Y-h
        if min(a,b) >= 0:
            return ()
        if max(a,b) < 0:
            return tuple((s,r-s,0,0) for r in range(2*p+1,d,p)
                         for s in range(1,r) if a*s+b*(r-s)==1-d)
        g = gcd(abs(a),abs(b))
        ds,du = abs(b)//g,abs(a)//g
        mult = p//gcd(p,ds+du)
        ds,du = ds*mult,du*mult
        dr = ds+du
        out = []
        for r0 in range(1,dr+1,p):
            s0,rem = divmod(1-d-b*r0,a-b)
            if rem:
                continue
            u0 = r0-s0
            if (not ds and s0<1) or (not du and u0<1):
                continue
            j = max(0, -((r0-2*p-1)//dr),
                    -((s0-1)//ds) if ds else 0,
                    -((u0-1)//du) if du else 0)
            s,u = s0+j*ds,u0+j*du
            assert s>=1 and u>=1 and s+u>=2*p+1 and (s+u)%p==1
            assert a*s+b*u==1-d and a*ds+b*du==0
            out.append((s,u,ds,du))
        return tuple(out)

    @cache
    def lengths(A,B,z):
        return tuple(sorted({i+j for i in range(A+1) for j in range(B+1)
                             if (i-j)%p==z}))

    @lru_cache(120000)
    def fold(A,B,z,n):
        if not n:
            return 1
        ls = lengths(A,B,z)
        out = 1
        for _ in range(n):
            new = 0
            for j in ls:
                new |= out << j
            out = new
            if not out:
                break
        return out

    def parts(A,B,F,H,s,u,t,w):
        # Complement the choice on the second class to encode M-right.
        x = fold(A,B,(-t)%p,s)
        y = fold(F,H,(F-H+w*t)%p,u)
        return x,y,u*(F+H)

    def hit(parts,K):
        x,y,M = parts
        d = K-M
        return bool(x & ((y << d) if d>=0 else (y >> -d)))

    @cache
    def diag(C,E):
        return tuple(sorted(((a-b,a+b) for a in range(C+1)
                             for b in range(E+1)),
                            key=lambda pair:(abs(pair[0]),pair[1],pair[0])))

    def indexed(s,u,w,A,B,F,H,C,E):
        D = (s+u)*(p-1)+1
        counts = {}
        for t in range(-E,C+1):
            v = [1]+[0]*D
            for n,W,P,Q in ((s,1,A,B),(u,w,F,H)):
                coeff = Counter()
                for a in range(P+1):
                    for b in range(Q+1):
                        if (a-b+W*t)%p==0:
                            coeff[a+b] += comb(P,a)*comb(Q,b)
                for _ in range(n):
                    y = [0]*(D+1)
                    for j,c in coeff.items():
                        for i in range(D-j+1):
                            y[i+j] += c*v[i]
                    v = y
            counts[t] = sum(comb(C,a)*comb(E,a-t)*v[D-2*a+t]
                            for a in range(max(t,0),min(C,E+t)+1)
                            if 0<=D-2*a+t<=D)
        assert not any(counts.values())
        print("COUNTEREXAMPLE",dict(p=p,s=s,u=u,w=w,A=A,B=B,F=F,H=H,
              C=C,E=E,D=D,k=D//p,length=2*D-1),counts,flush=True)

    stats = Counter()
    open_examples = []
    max_m = max_step = 0
    for X in range(2*h+1):
        for Y in range(2*h+1):
            for d in range(2,2*h+1):
                for s,u,ds,du in families(X,Y,d):
                    D = (s+u)*(p-1)+1
                    K = (ds+du)*(p-1)
                    max_m = max(max_m,(s+u-1)//p)
                    max_step = max(max_step,(ds+du)//p)
                    cs = range(max(0,d-h),min(h,d)+1)
                    for A in range(max(0,X-h),min(h,X)+1):
                        B=X-A
                        for F in range(max(0,Y-h),min(h,Y)+1):
                            H=Y-F
                            if min(A,B,F,H)>=p-1:
                                continue
                            finite = not K
                            if hit(parts(A,B,F,H,s,u,0,1),D) and (
                                finite or hit(parts(A,B,F,H,ds,du,0,1),K)):
                                stats["finite" if finite else "rays certified at base"] += len(cs)*len(ws)
                                continue
                            for w in ws:
                                base = [parts(A,B,F,H,s,u,t,w) for t in range(p)]
                                # If the increment supplies exactly K axis terms
                                # at the same residue, concatenate it repeatedly;
                                # the original diagonal choices are never changed.
                                pump = [finite or hit(parts(A,B,F,H,ds,du,t,w),K)
                                        for t in range(p)]
                                for C in cs:
                                    E=d-C
                                    base_hit=False
                                    for t,j in diag(C,E):
                                        z=t%p
                                        if hit(base[z],D-j):
                                            base_hit=True
                                            if pump[z]:
                                                stats["finite" if finite else "rays certified at base"] += 1
                                                break
                                    else:
                                        if not base_hit:
                                            indexed(s,u,w,A,B,F,H,C,E)
                                            return True
                                        stats["base hit but ray still open"] += 1
                                        if len(open_examples)<8:
                                            open_examples.append((s,u,ds,du,w,A,B,F,H,C,E))
    print("ALL-RANK DECOMPOSITION",p,dict(stats),"max base m",max_m,
          "max increment in m",max_step,"open examples",open_examples,flush=True)
    return False

test_all_ranks(5)
```
