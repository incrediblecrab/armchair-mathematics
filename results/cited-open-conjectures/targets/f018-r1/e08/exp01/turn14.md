```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
from time import monotonic

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def direct(case,r):
    words=(("", "a", "u", "au", "ut"),("", "c", "s", "su"),
           ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
           ("", "u", "ut"))
    W={(0,)*5:1}
    for ws,p in zip(words,(*case,r)):
        shifts=[tuple(w.count(v) for v in "acust") for w in ws]
        for _ in range(p):
            V=defaultdict(int)
            for x,w in W.items():
                for step in shifts:
                    V[tuple(i+j for i,j in zip(x,step))]+=w
            W=V
    return W

# X=(1+a)(1+u)+ut, L=1+a+t. The identity (1+u)L=X+t
# removes the competing sources of s before extracting a,u,t.
# If m<=G, condition on g marked D slots. Expand (X+t)^g and
# distinguish d marked D slots contributing X. All other slots can
# be assigned by choosing k c marks and then m-d additional s marks.
def highpaths(case,r,i,k,l,m,h):
    A,D,E,F=case
    N,G=D+E,E+F
    G0=G-m
    assert G0>=0 and G0+l>=i
    out={}
    for d in range(min(D,m)+1):
        H=C(D,d)*C(N-d,k)*C(D+G-d-k,m-d)
        if not H:
            continue
        for p in range(max(0,l-r),min(A+d,l)+1):
            for q in range(max(0,i-G0-p),min(i,A+d-p)+1):
                w=(H*C(A+d,p)*C(r,l-p)*C(A+d-p,q)
                   *C(G0+p,i-q)*C(G0+l-i+q,h-m+d))
                if w:
                    out[d,p+q,q]=w
    return out

# In the latent nodes (0,d,p+q,q), every remaining reciprocal
# factorial is a translate of a node difference (the translate may
# depend affinely on r). The five factorial ratios below have fixed
# nonnegative offsets E,F,A,G-m,G-m+l-i. Their arguments are also
# translates of node differences. Hence termwise floor/ceil dominance
# and discrete Prekopa-Leindler apply even when h-r>A+m.
def weightcheck(case,r,i,k,l,m,h,key,w):
    A,D,E,F=case
    N,G=D+E,E+F
    d,z,q=key
    p=z-q
    top=factorial(D)
    bot=1
    for v,offset in ((D-d,E),(N-d-k,F),(d,A),(p,G-m),(q,G-m+l-i)):
        top*=factorial(v+offset)
        bot*=factorial(v)
    for v in (m-d,k,D+G-k-m,l-p,r-l+p,A+d-z,i-q,
              G-m-i+z,h-m+d,G+l-i+q-h-d):
        bot*=factorial(v)
    assert w*bot==factorial(r)*top

# For m>G, distinguish d UNmarked E/F slots contributing X instead.
# If T=D+G-m is the number of unmarked slots, then H(k,d) counts a
# T-subset, k distinguished slots of types D/E and d of types E/F.
# The two distinguished subsets may overlap on E.
@cache
def Htab(D,E,F,T):
    H=[[0]*(T+1) for _ in range(T+1)]
    for x in range(min(D,T)+1):
        for y in range(max(0,T-x-E),min(F,T-x)+1):
            w=C(D,x)*C(F,y)*C(E,T-x-y)
            for k in range(T-y+1):
                ck=w*C(T-y,k)
                for d in range(T-x+1):
                    H[k][d]+=ck*C(T-x,d)
    return H

def compressed(case,r,i,k,l,m,h):
    A,D,E,F=case
    G,n=E+F,A+r
    T=D+G-m
    H=Htab(D,E,F,T)
    return sum(w*C(A+d,i)*C(n+d-i,h-G+d)*C(n+m-h,l-h+G-d)
               for d,w in enumerate(H[k]))

for case in [(2,4,3,4),(1,3,4,5),(3,2,2,5),(1,6,2,4),(2,5,1,5)]:
    A,D,E,F=case
    G=E+F
    stats=Counter()
    tables=[]
    for rr in range(5):
        W=direct(case,rr)
        ts={}
        for load,val in W.items():
            i,k,l,m,h=load
            if m>G:
                assert compressed(case,rr,*load)==val
                stats["m>G coefficients"]+=1
                continue
            if i>G-m+l:
                continue
            t=highpaths(case,rr,*load)
            assert sum(t.values())==val,(case,rr,load)
            for key,w in t.items():
                weightcheck(case,rr,*load,key,w)
            ts[load]=t
            stats["m<=G coefficients"]+=1
        tables.append((W,ts))
        if rr<2:
            continue
        (WL,TL),(WM,TM),(WR,TR)=tables[-3:]
        r=rr-1
        for (i,k0,l,m,h0),left in WL.items():
            k,h=k0+1,h0+1
            q0,q,q1=(i,k0,l,m,h0),(i,k,l,m,h),(i,k+1,l,m,h+1)
            right=WR.get(q1,0)
            if not right:
                continue
            assert (r+1)*WM.get(q,0)**2>=r*left*right
            if h-r<=A+m:
                continue
            assert m+i<G and q0 in TL and q1 in TR
            stats["high-t endpoint joins"]+=1
            if i and m:
                stats["mixed high-t joins"]+=1
            M=TM.get(q,{})
            for x,v in TL[q0].items():
                for y,w in TR[q1].items():
                    lo=tuple((a+b)//2 for a,b in zip(x,y))
                    hi=tuple(a+b-z for a,b,z in zip(x,y,lo))
                    assert (r+1)*M.get(lo,0)*M.get(hi,0)>=r*v*w
                    stats["high-t latent pairs"]+=1
        del tables[:-2]
    print("case",case,dict(stats),flush=True)

# The remaining region m>max(D+E,E+F) is precisely T<min(D,F).
# In the compressed expression, whenever a term is nonzero,
# C(n+d-i,h-G+d)=C(n+d-i,n+G-h-i) has FIXED lower index.
# All three binomial factors are consequently log-concave functions
# of d or r+d. So ordinary midpoint dominance of H alone would suffice.
start=monotonic()
pairs=joins=bad=0
first=None
for T in range(2,17):
    count=fail=0
    for D in (T+1,2*T+1,8*T):
        for E in (1,2,T,4*T,16*T):
            for F in (T+1,3*T,9*T):
                H=Htab(D,E,F,T)
                for k in range(1,T):
                    joins+=1
                    for x,L in enumerate(H[k-1]):
                        for y,R in enumerate(H[k+1]):
                            if not L*R:
                                continue
                            z=(x+y)//2
                            mid=H[k][z]*H[k][x+y-z]
                            count+=1
                            if mid<L*R:
                                fail+=1
                                if first is None:
                                    first=(D,E,F,T,k,x,y,L,H[k][z],H[k][x+y-z],R)
    pairs+=count
    bad+=fail
    print("unmarked T",T,"H endpoint pairs, bad:",count,fail,flush=True)
    if monotonic()-start>120:
        break
print("H pairs, bad, first:",pairs,bad,first)
```
