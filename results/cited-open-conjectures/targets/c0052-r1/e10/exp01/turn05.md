```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache

# Certify whole parameter rays (2h+b, 2,...,2), not just sampled h.
# D is distance from the nominal top row: i=floor(N/2)-D.
DM, J, H = 9, 4, 512
DEG = 3*DM + 1

def bn(a,k):
    return comb(a,k) if 0 <= k <= a else 0

def first(h,b):
    r=2*h+b
    def luc(k):
        j=h-k
        return r*bn(r-j,j)//(r-j) if 0<=j<=h else 0
    R=[]
    for D in range(DM+1):
        m=D+b-1
        z=bn(r-1-m,m) if D<=h else 0
        row=[z*luc(k)*luc(D-k) for k in range(D+1)]
        assert all(w%r==0 for w in row)
        R.append([w//r for w in row])
    return R

def two(R,h,b):
    S=[[0]*(D+1) for D in range(DM+1)]
    for D,row in enumerate(R):
        for k,w in enumerate(row):
            if not w: continue
            x,y,z=2*(h-D)+1-b,2*k+b,2*(D-k)+b
            for u,v,e in ((2,0,x*(x-1)//2),(0,2,y*(y-1)//2),
                          (0,0,z*(z-1)//2),(1,1,x*y+x+y),
                          (1,0,x*z+x+z),(0,1,y*z+y+z)):
                if e and D+u<=DM:
                    S[D+u][k+1-v]+=w*e
    return S

@lru_cache(None)
def basis(d):
    return [[sum((-1)**(k-j)*bn(k,j)*bn(d-k,i-j) for j in range(k+1))
             for k in range(d+1)] for i in range(d+1)]

def ang(row):
    return tuple(sum(a*c for a,c in zip(line,row)) for line in basis(len(row)-1))

def cur(a,b):
    return tuple(4*(((j+2)*(j+1)*a[j+2] if j+2<len(a) else 0)
                    -(j+b)**2*a[j]) for j in range(len(a)))

def val(a,s):
    m,n=s.numerator,s.denominator
    x=a[-1]; g=1
    for c in a[-2::-1]:
        g*=n; x=x*m+c*g
    return x

def sign(x): return (x>0)-(x<0)

def mesh(d,b):
    lim=lambda D: ang([bn(2*(D+b),2*k+b) for k in range(D+1)])
    a,k=lim(d),lim(d+1)
    # Choose brackets safely inside each limiting gap, not right next
    # to the root (which would needlessly raise the uniform threshold).
    grid=[Q(j,128) for j in range(-128,129)]
    def cut(f):
        ans=[]
        for l,r in zip(grid,grid[1:]):
            if not val(f,l): ans.append(l)
            elif val(f,l)*val(f,r)<0: ans.append((l+r)/2)
        return ans
    aa,kk=cut(a),cut(k)
    assert len(aa)==d and len(kk)==d+1
    result=[Q(-1)]
    for j in range(d):
        assert kk[j]<aa[j]<kk[j+1]
        result.extend(((kk[j]+aa[j])/2,(aa[j]+kk[j+1])/2))
    result.append(Q(1))
    return result

meshes={(d,b):mesh(d,b) for d in range(1,DM) for b in (0,1)}

def sturm_pr(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    g=gcd(*a)
    return tuple(x//g for x in a)

def rem(a,b):
    if b[-1]<0: b=tuple(-x for x in b)
    while len(a)>=len(b):
        off=len(a)-len(b)
        g=gcd(b[-1],a[-1])
        q,v=b[-1]//g,a[-1]//g
        a=[q*x for x in a]
        for j,c in enumerate(b): a[off+j]-=v*c
        a=sturm_pr(a)
    return a

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return sturm_pr(c)

def variations(s):
    k=[x>0 for x in s if x]
    return sum(i!=j for i,j in zip(k,k[1:]))

def tarski(a,query):
    a=sturm_pr(a)
    if len(a)<=1: return 0
    assert a[0] and sum(a)
    u=a
    v=rem(mul(tuple(i*x for i,x in enumerate(a) if i),rem(query,a)),a)
    l,r=[u[0]],[sum(u)]
    while v:
        l.append(v[0]);r.append(sum(v))
        u,v=v,tuple(-x for x in rem(u,v))
    return variations(l)-variations(r)

def probes(j,b,d,A,K,C):
    pts=meshes[d,b]
    for k,s in enumerate(pts):
        # Both endpoints of an anchor bracket must have the same K
        # sign, opposite C sign. In each remaining gap both alternate.
        gap_sign=(-1)**(d+1+(k+1)//2)
        yield (j,b,d,k,'K'),gap_sign*val(K,s)
        yield (j,b,d,k,'C'),-gap_sign*val(C,s)
        if 0<k<len(pts)-1:
            yield (j,b,d,k,'A'),(-1)**(d+k//2)*val(A,s)

def run():
    from collections import defaultdict
    table=defaultdict(list)
    for h in range(H,H+DEG+2):
        for b in (0,1):
            R=first(h,b)
            for j in range(J+1):
                for d in range(1,DM):
                    A,K=map(ang,R[d:d+2])
                    C=cur(K,b)
                    for key,x in probes(j,b,d,A,K,C): table[key].append(x)
                if j<J: R=two(R,h+j,b)
    # Binomial-basis certificate in h-H: all forward differences at H
    # are nonnegative, the value is positive, and the next difference
    # vanishes. Degree bound: first row D has degree <=3D+1; a two-copy
    # term from D to D+u adds at most u to the h-degree (u=0,1,2).
    nz=0; maxdeg=0
    for key,seq in table.items():
        assert seq[0]>0,(key,"bad mesh at H")
        for t in range(DEG+2):
            if seq[0]<0 or (t>DEG and seq[0]!=0):
                print("ray certificate failed",key,"difference order",t,"sign",sign(seq[0]))
                return
            if seq[0]: nz+=1; maxdeg=max(maxdeg,t)
            seq=[v-u for u,v in zip(seq,seq[1:])]
    print("rays",2*(J+1)*(DM-1),"threshold",H,"positive polynomials",len(table),
          "positive forward differences",nz,"maximum degree",maxdeg,flush=True)
    ct=anchors=0
    for h in range(1,H):
        for b in (0,1):
            R=first(h,b)
            for j in range(J+1):
                for d in range(1,min(DM,h+j)):
                    A,K=map(ang,R[d:d+2])
                    C=cur(K,b)
                    e=d%2
                    A=sturm_pr(A[e::2]); K=sturm_pr(K[1-e::2]); C=sturm_pr(C[1-e::2])
                    assert len(A)==1+d//2
                    if tarski(A,mul(K,C))!=-d//2+(d%2) or (e and K[0]*C[0]>=0):
                        # -floor(d/2) is the target for positive s²-roots.
                        if tarski(A,mul(K,C))!=-(d//2) or (e and K[0]*C[0]>=0):
                            print("finite exception",h,b,j,d,"rows",R[d:d+2],flush=True)
                            return
                    ct+=1;anchors+=d
                if j<J: R=two(R,h+j,b)
    print("finite h below threshold: pairs,anchors",ct,anchors)
    h,b,d=4,0,3
    R=first(h,b)
    A,K=map(ang,R[d:d+2]); C=cur(K,b)
    scale=gcd(*K)
    print("example (8), i=1, s=cos(2theta): A,K,C ascending",
          sturm_pr(A),tuple(x//scale for x in K),tuple(x//scale for x in C))
run()
```
