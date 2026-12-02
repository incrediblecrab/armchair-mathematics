```python
from functools import cache
from fractions import Fraction
from math import comb, gcd, log2, floor
from hashlib import sha256
import numpy as np

def rank(a,b):
    return min(3,min(2,a)+b)

def cyclic(a,b):
    return ((not a or rank(a-1,b)==rank(a,b)) and
            (not b or rank(a,b-1)==rank(a,b)))

@cache
def H(a,b):
    if a and rank(a-1,b)<rank(a,b):
        return H(a-1,b)
    if b and rank(a,b-1)<rank(a,b):
        return H(a,b-1)
    if a+b==0:
        return (1,)
    q=a+b-rank(a,b)
    out=[0]*q+[(-1)**q]
    for i in range(a+1):
        for j in range(b+1):
            if (i,j)==(a,b) or not cyclic(i,j):
                continue
            d=q-(i+j-rank(i,j))
            m=comb(a,i)*comb(b,j)
            for e,v in enumerate(step(i,j,d)):
                out[e]+=m*v
    assert out.pop()==0 and out==out[::-1]
    return tuple(out)

@cache
def step(i,j,d):
    p=H(i,j)
    s=0
    out=[]
    for t in range(len(p)+d):
        if t<len(p):
            s+=p[t]
        if t>d:
            s-=p[t-d-1]
        out.append(s if d%2 else -s)
    return tuple(out)

def gamma(p):
    v=list(p)
    L=len(v)-1
    g=[]
    for i in range(L//2+1):
        g.append(v[i])
        for t in range(L-2*i+1):
            v[i+t]-=g[-1]*comb(L-2*i,t)
    assert not any(v)
    return tuple(g)

G={(n,k):gamma(H(k,n-k)) for n in range(10,41) for k in (0,*range(3,n))}
payload="\n".join(f"{n}:{k}:"+",".join(map(str,g)) for (n,k),g in sorted(G.items()))
assert sha256(payload.encode()).hexdigest()=="39107b8a442ec0656672daf821908534e16bc0229325efcf3b137e32155f329e"

@cache
def vertices(n,K):
    # Fix one K-block. All OTHER blocks use pairs outside that block,
    # including at least C(l-1,2) pairs entirely among its n-K outsiders.
    # Return (i,h_i numerator,j,h_j numerator,common denominator).
    P=comb(n,2)-comb(K,2)
    Q=comb(n-K,2)
    v=[(0,0,0,0,1)]
    sizes=list(range(3,min(K,n-K+1)+1))
    for i in sizes:
        a,b=comb(i,2),comb(i-1,2)
        cap=min(Fraction(P,a),Fraction(Q,b))
        v.append((i,cap.numerator,0,0,cap.denominator))
        for j in sizes:
            if j<=i:
                continue
            c,e=comb(j,2),comb(j-1,2)
            det=a*e-b*c
            u,w=P*e-Q*c,Q*a-P*b
            assert det>0
            if u>0 and w>0:
                v.append((i,u,j,w,det))
    return v

def atminus(g,t):
    if t is None:
        return (-1)**(len(g)-1)*g[-1]
    p,q=t.numerator,t.denominator
    a=g[-1]
    B=1
    for v in reversed(g[:-1]):
        B*=q
        a=B*v-p*a
    return a

@cache
def values(n,t,sgn):
    return {k:sgn*atminus(G[n,k],t) for k in (0,*range(3,n))}

def bound(n,t,sgn,large):
    v=values(n,t,sgn)
    base=v[0]
    if base<=0:
        return False,None
    d={k:y-base for k,y in v.items()}
    low,den=base,1
    for K in large:
        for i,u,j,w,b in vertices(n,K):
            y=b*v[K]+u*d[i]+w*d[j]
            if y<=0:
                return False,(K,i,u,j,w,b)
            if y*den<low*b:
                low,den=y,b
    return True,Fraction(low,den*base)

def dyadic(t):
    s=floor(log2(t))-8
    return round(t/(2.**s))*Fraction(2)**s

def proposed(g):
    roots=np.roots(np.array(g[::-1],dtype=float))
    assert all(abs(z.imag)<1e-7*abs(z.real) and z.real<0 for z in roots)
    a=sorted(-z.real for z in roots)
    ans=[[Fraction(0)]]
    for lo,hi in zip(a,a[1:]):
        weights=[0.5]
        for j in range(2,7):
            weights.extend(k/2**j for k in range(1,2**j,2))
        ans.append(list(dict.fromkeys(dyadic(lo**(1-w)*hi**w) for w in weights)))
    return ans+[[None]]

cert=[]
common=[]
split=[]
gaps=[]
globalmargin=Fraction(1)
for n in range(10,41):
    large=tuple(range(3,n))  # n-1 is the coloop case: its vertex list has no other sizes.
    gr=proposed(G[n,0])
    choices=[]
    failed=[]
    for j,candidates in enumerate(gr):
        s=(-1)**j
        for t in candidates:
            ok,margin=bound(n,t,s,large)
            if ok:
                choices.append(t)
                globalmargin=min(globalmargin,margin)
                cert.append((n,j,"all",str(t)))
                break
        else:
            failed.append(j)
            choices.append("split")
            for K in large:
                for t in candidates:
                    ok,margin=bound(n,t,s,(K,))
                    if ok:
                        cert.append((n,j,K,str(t)))
                        globalmargin=min(globalmargin,margin)
                        break
                else:
                    gaps.append((n,j,K))
    if failed:
        split.append((n,failed))
    else:
        common.append(n)
    if n in (10,20,30,40):
        print("n",n,"common separators t for G(-t):",list(map(str,choices)),flush=True)
print("All degrees with common separators, n =",common)
print("Indices needing splits:",split)
print("Uncertified largest-block cases:",len(gaps),gaps[:100])
print("Min certified signed value / signed uniform value:",globalmargin)
print("certificate SHA256",sha256(repr(cert).encode()).hexdigest())
```
