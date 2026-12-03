```python
from math import comb, gcd
from functools import cache
from collections import defaultdict, Counter
from itertools import combinations_with_replacement

# Independent transfer directly in p=x-1, q=y^2+z^2, s=yz.
# Put T=uU. Then T=u*x+u^2*S(T), where
# Q(T)=((1+T^2)*q+4*T*s)/(1-T^2)^2 = V^2+W^2,
# S(T)=((1+T^2)*s+T*q)/(1-T^2)^2 = VW.
# Homogeneity lets us set q=1 inside a fixed (q,s)-degree.
def times(poly, terms):
    out = defaultdict(int)
    for (i,j),v in poly.items():
        for k,l,w in terms:
            out[i+k,j+l] += v*w
    return dict(out)

@cache
def numerator(b,e):
    if b:
        return times(numerator(b-1,e), ((0,0,1),(2,0,1),(1,1,4)))
    if e:
        return times(numerator(0,e-1), ((0,1,1),(2,1,1),(1,0,1)))
    return {(0,0):1}

@cache
def derivnum(b,e,k):
    # Numerator of (Q^b S^e)' S^k over (1-T^2)^(2*(b+e+k)+1).
    out = defaultdict(int)
    if b:
        for ij,v in times(numerator(b-1,e+k),
                          ((1,0,6),(3,0,2),(0,1,4),(2,1,12))).items():
            out[ij] += b*v
    if e:
        for ij,v in times(numerator(b,e+k-1),
                          ((1,1,6),(3,1,2),(0,0,1),(2,0,3))).items():
            out[ij] += e*v
    return dict(out)

@cache
def kernel(b,e,k,m):
    L = m+k
    if L == 0:
        return ((e,1),)
    t = b+e+k
    out = defaultdict(int)
    for (i,j),v in derivnum(b,e,k).items():
        diff = L-1-i
        if diff >= 0 and not diff%2:
            out[j] += v*comb(diff//2+2*t,2*t)
    ans = []
    for j,v in out.items():
        val,rem = divmod(v*comb(L,k),L)
        assert rem == 0
        if val:
            ans.append((j,val))
    return tuple(ans)

@cache
def transfer(h,r,cap):
    a,b,e = h
    out = defaultdict(int)
    for j in range(min(r,a)+1):
        for k in range(min((r-j)//2,cap-a-b-e)+1):
            m = r-j-2*k
            t = b+e+j+k
            for f,v in kernel(b,e+j,k,m):
                v *= comb(a,j)
                for l in range(min(m,cap-t-(a-j))+1):
                    out[a-j+l,t-f,f] += comb(m,l)*v
    return tuple(out.items())

@cache
def tail(h,suffix,d):
    cap = d+1
    if not suffix:
        a,b,e = h
        return tuple(int(h==(0,d-2*j,2*j+1)) for j in range(d//2+1))
    out = [0]*(d//2+1)
    for dst,m in transfer(h,suffix[0],cap):
        for i,v in enumerate(tail(dst,suffix[1:],d)):
            out[i] += m*v
    return tuple(out)

def newton(s):
    out = []
    while s:
        out.append(s[0])
        s = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(s,s[1:])]
    return out

def mixed5(g,h):
    a,b,c = g
    A,B,C = h
    return b*B-2*(a*C+A*c)

def evalneg(v,num,den):
    return sum(c*(-num)**j*den**(len(v)-1-j) for j,c in enumerate(v))

for d,start,suffix,bound in [(5,13,(1,2,1),18),(6,15,(),21)]:
    cap = d+1
    H = [(a,b,2*c) for a in range(cap+1) for b in range(cap-a+1)
         for c in range((cap-a-b)//2+1)]
    V = [[tail(h,(start+2*n,)+suffix,d) for n in range(2*bound+1 if d==5 else bound+1)]
         for h in H]
    if d==5:
        assert V[H.index((1,0,0))][0] == (27998334,769604472,1650928552)
        cnt = Counter()
        for i,j in combinations_with_replacement(range(len(H)),2):
            s = [(mixed5(x,y),) for x,y in zip(V[i],V[j])]
            cnt.update((x[0]>0)-(x[0]<0) for x in newton(s))
        assert cnt == {0:15300,1:31875}
        print("independent quintic polarization check",dict(cnt))
    else:
        assert V[H.index((1,0,0))][0] == (420,21000,103740,36120)
    dif = [u for s in V for u in newton(s[:bound+1])]
    nonzero = [u for u in dif if any(u)]
    print("degree",d,"Newton row vectors (zero,nonzero)",len(dif)-len(nonzero),len(nonzero),
          "coordinate minima on nonzero vectors",tuple(map(min,zip(*nonzero))))
    assert all(min(u)>0 for u in nonzero)

    # Compress the root certificate to rational signs, if possible. Check
    # every nonzero Newton vector itself, not just finitely many parameters.
    neg, pos = [], []
    for den in range(1,33):
        for num in range(1,5*den+1):
            if gcd(num,den)!=1:
                continue
            vals = [evalneg(u,num,den) for u in nonzero]
            if max(vals)<0:
                neg.append((num,den,-max(vals)))
            if min(vals)>0:
                pos.append((num,den,min(vals)))
    if d==5 and neg:
        q = min(neg,key=lambda p:(max(p[:2]),sum(p[:2])))
        print("all quintic Gamma negative at -num/den; (num,den,min scaled margin)",q)
    elif d==6:
        pairs = [(p,q) for p in pos for q in neg if p[0]*q[1]>q[0]*p[1]]
        if pairs:
            p,q = min(pairs,key=lambda pq:(max(pq[0][:2]+pq[1][:2]),
                                            sum(pq[0][:2]+pq[1][:2])))
            print("all sextic Gamma positive then negative; (num,den,min scaled margin)",p,q)
        else:
            print("no common sextic sign brackets on this rational grid")
    else:
        print("no common quintic sign bracket on this rational grid")
```
