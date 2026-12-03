```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random
from time import monotonic
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Direct cyclic-class sieve in Co1 for the mass not visible in the
# three Leech/2Leech point stabilizers. Work with both lifts in Co0.
G=4157776806543360000
E=np.eye(24,dtype=np.int64)
J=8*E
rng=Random(8924325)
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
bs=[(pol<<j)|((pol.bit_count()%2)<<23) for j in range(12)]
code={0}
for w in bs:
    code |= {x^w for x in code}
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
octads=sorted(w for w in code if w.bit_count()==8)
gen=[8*E[0]]+[4*(E[i]-E[0]) for i in range(1,24)]
gen += [np.array([2*((w>>j)&1) for j in range(24)]) for w in bs]
gen += [np.ones(24,dtype=np.int64)-4*E[0]]
Bm=hermite_normal_form(Matrix(np.array(gen).T))
B=np.array(Bm,dtype=np.int64)
Bi=np.array(8*Bm.inv(),dtype=np.int64)
assert abs(Bm.det())==2**36 and np.array_equal(Bi@B,J)
short=[]
for i,j in combinations(range(24),2):
    for s in (-4,4):
        short.append(4*E[i]+s*E[j])
for o in octads:
    ii=list(bits(o))
    for a in range(0,256,2):
        if not a.bit_count()%2:
            w=np.zeros(24,dtype=np.int64)
            w[ii]=[-2 if a>>k&1 else 2 for k in range(8)]
            short.append(w)
for a in sorted(code):
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)])
    for k in range(24):
        u=w.copy()
        u[k]*=-3
        if u[0]>0:
            short.append(u)
V=np.array(short,dtype=np.int16)
n=len(V)
assert n==98280 and np.all(np.sum(V*V,axis=1)==32)
W=np.vstack((V,-V))
bw=2**np.arange(24,dtype=np.int64)
def nofixed(x):
    z=Bi@x.T@B
    assert not (z%64).any()
    rows=(((z//64-E)%2)@bw).tolist()
    piv={}
    for w in rows:
        while w:
            i=w.bit_length()-1
            if i not in piv:
                piv[i]=w
                break
            w^=piv[i]
        else:
            return False
    return True
def mul(x,y):
    z=x@y
    assert not (z%8).any()
    return z//8
def powers(x):
    a=[J]
    while True:
        t=mul(a[-1],x)
        if np.array_equal(t,J) or np.array_equal(t,-J):
            return a, int(t[0,0]//8)
        a.append(t)
        assert len(a)<=150
def get(a,sg,k):
    q,r=divmod(k,len(a))
    return (-a[r] if sg<0 and q%2 else a[r])
def tracekey(a,sg):
    d=len(a)
    tr=[int(t.trace()) for t in a]
    return (d,min(tuple(s**(i%2)*sg**((e*i//d)%2)*tr[e*i%d]
                        for i in range(1,d+1)) for e in range(1,d+1)
                  if gcd(e,d)==1 for s in (1,-1)))
perms=[list(range(1,23))+[0,23],
       [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0],
       [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]]
tet=(3<<22)|3
sxt=[tet]+[o^tet for o in octads if o&tet==tet]
A=-2*E
for o in sxt:
    ii=list(bits(o))
    A[np.ix_(ii,ii)]+=1
A[list(bits(tet)),:]*=-1
gs=[8*E[p] for p in perms]+[4*A,8*np.diag([-1 if 0xc00571>>i&1 else 1 for i in range(24)])]
assert all(np.array_equal(x@x.T,64*E) and not (Bi@x.T@B%64).any() for x in gs)
pool=(gs+[x.T for x in gs])*3
def walk():
    i,j=rng.sample(range(len(pool)),2)
    pool[j]=mul(pool[j],pool[i] if rng.randrange(2) else pool[i].T)
    return pool[j]
for _ in range(300):
    walk()
candidates={}
for _ in range(2600):
    x=walk()
    if not nofixed(x):
        continue
    a,sg=powers(x)
    key=tracekey(a,sg)
    if key not in candidates:
        candidates[key]=x
        for e in range(2,len(a)):
            if len(a)%e==0 and nofixed(a[e]):
                b,ss=powers(a[e])
                candidates.setdefault(tracekey(b,ss),a[e])
print("Co1 no-mod2-fixed candidate trace signatures by projective order:",
      sorted(Counter(d for d,k in candidates).items()),flush=True)

# Number the oriented short vectors using an injective linear hash.
# Hash values only perform lookup: the transformed coordinates are checked.
hvec=np.array([rng.randrange(-2**53,2**53) for _ in range(24)],dtype=np.int64)
hh=W@hvec
si=np.argsort(hh)
sortedh=hh[si]
assert np.all(sortedh[:-1]!=sortedh[1:])
def action(x):
    z=V@x.astype(np.int16)
    assert not (z%8).any()
    z//=8
    idx=si[np.searchsorted(sortedh,z@hvec)]
    assert np.array_equal(W[idx],z)
    return np.r_[idx,(idx+n)%(2*n)].astype(np.int32)
prime=1009
def addrow(piv,v):
    a=v.astype(np.int64)%prime
    for j in sorted(piv):
        if a[j]:
            a=(a-a[j]*piv[j])%prime
    loc=np.flatnonzero(a)
    if not len(loc):
        return False
    j=int(loc[0])
    piv[j]=a*pow(int(a[j]),-1,prime)%prime
    return True

class Cutoff(Exception):
    pass
end=monotonic()+226
def measure(x,limit):
    ax,sg=powers(x)
    d=len(ax)
    p=action(x)
    orb=np.empty((d,2*n),dtype=np.int32)
    orb[0]=np.arange(2*n,dtype=np.int32)
    for i in range(1,d):
        orb[i]=p[orb[i-1]]
    # Autocorrelations determine strong necessary conditions on an
    # image of the first vector of each independent orbit.
    profile=np.empty((d,n),dtype=np.int8)
    for i in range(d):
        profile[i]=np.einsum('ij,ij->i',V,W[orb[i,:n]],dtype=np.int16)
    k=min(10,d-1)
    hv=np.zeros(n,dtype=np.int64)
    for i in range(1,k+1):
        hv=hv*71+profile[i]+32
    _,back,cnt=np.unique(hv,return_inverse=True,return_counts=True)
    order=np.argsort(cnt[back],kind="stable")
    piv={}
    anchors=[]
    base=[]
    begin=0
    while len(base)<24:
        while begin<n and not addrow(dict(piv),V[order[begin]]):
            begin+=1
        assert begin<n
        u=int(order[begin])
        L=0
        while L<d and addrow(piv,W[orb[L,u]]):
            base.append(int(orb[L,u]))
            L+=1
        assert L
        anchors.append((u,L))
    base=np.array(base,dtype=np.int32)
    vb=W[base].astype(np.int64)
    vi=np.array(Matrix(vb).inv_mod(prime),dtype=np.int64)
    assert np.array_equal(vi@vb%prime,E)
    def cntmaps(e,eps,first):
        # y = eps*x^e on row vectors; count t modulo its global sign.
        if any(int(ax[i].trace())!=int((eps**(i%2)*get(ax,sg,e*i)).trace())
               for i in range(d+1) if i<d):
            return 0
        if eps**(d%2)*sg**e!=sg:
            return 0
        y=eps*ax[e%d] if e<d else eps*get(ax,sg,e)
        cand=[]
        shifts=np.arange(d,dtype=np.int64)*e
        signs=np.array([eps**(i%2)*sg**((i*e//d)%2) for i in range(d)],dtype=np.int8)
        for j,(u,L) in enumerate(anchors):
            a=np.arange(n,dtype=np.int32)
            for i in range(1,d):
                a=a[profile[shifts[i]%d,a]==signs[i]*profile[i,u]]
                if not len(a):
                    return 0
            if j:
                a=np.r_[a,a+n]
            cand.append(a)
        def rec(j,mapped):
            if monotonic()>limit:
                raise Cutoff
            if j==len(anchors):
                z=(8*vi@W[mapped])%prime
                z[z>prime//2]-=prime
                if np.any(np.abs(z)>8) or not np.array_equal(z@z.T,64*E):
                    return 0
                return int(not (Bi@z.T@B%64).any() and np.array_equal(x@z,z@y))
            u,L=anchors[j]
            a=cand[j]
            for i,t in enumerate(mapped):
                a=a[W[a]@W[t]==int(V[u]@W[base[i]])]
                if not len(a):
                    return 0
            count=0
            for b in a:
                z=orb[shifts[:L]%d,b].copy()
                neg=(signs[:L]<0)
                z[neg]=(z[neg]+n)%(2*n)
                count+=rec(j+1,mapped+z.tolist())
                if first and count:
                    return 1
            return count
        return rec(0,[])
    cent=cntmaps(1,1,False)+cntmaps(1,-1,False)
    assert cent>=d and G%cent==0
    units=[e for e in range(1,d) if gcd(e,d)==1]
    aut=1+sum(any(cntmaps(e,s,True) for s in (1,-1)) for e in units[1:])
    assert len(units)%aut==0 and G%(cent*aut)==0
    return (d,cent,cent*aut,len(units)//aut),[L for u,L in anchors]

rows=[]
for key,x in sorted(candidates.items(),key=lambda z:-z[0][0]):
    if monotonic()>end or key[0]<7:
        break
    try:
        row,anchors=measure(x,min(end,monotonic()+15))
    except Cutoff:
        print("unresolved transporter, order",key[0],flush=True)
        continue
    rows.append(row)
    print("new no-fixed rational row (d,C,Ncyc,split)",row,
          "orbit-basis dimensions",anchors,flush=True)
visible={d:Fraction(q) for d,q in {
    1:"1/4157776806543360000",2:"39239/12752938598400",3:"341/176359680",
    4:"1061/11612160",5:"17/180000",6:"59/20736",7:"1/1176",8:"79/23040",
    9:"1/243",10:"1/96",11:"1/66",12:"133/2592",14:"1/56",15:"2/45",
    16:"1/32",18:"1/27",20:"3/40",21:"1/21",22:"1/22",23:"2/23",
    24:"5/72",28:"1/28",30:"1/15"}.items()}
for d,c,no,s in rows:
    visible[d]=visible.get(d,Fraction())+Fraction(s,c)
assert sum(visible.values())<=1
print("Certified Co1 masses by order:",{d:str(m) for d,m in sorted(visible.items())})
print("Uncertified mass",1-sum(visible.values()))
for name,h in [("3^6:2.M12",3**6*2*95040),("(A9 x S3)",181440*6),
    ("(A4 x G2(4)):2",12*251596800*2),("(A5 x J2):2",60*604800*2),
    ("(A6 x U3(3)).2",360*6048*2),("3.Suz:2",3*448345497600*2),
    ("2^(1+8).O8+(2)",512*348364800),("U6(2):S3",9196830720*6),
    ("3-local, primes 2,3,5",3**8*2**10*5),
    ("5-local, primes 2,3,5",5**5*2**7*3)]:
    miss=[d for d in visible if h%d]
    lb=sum((visible[d] for d in miss),Fraction())
    print(name,"missed orders",sorted(miss),"delta >=",lb,
          "EXCLUDED" if 325*lb>=89 else "inconclusive")
```
