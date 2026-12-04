```python
from base64 import b85decode
from zlib import decompress
from itertools import accumulate
from collections import Counter
from functools import reduce, lru_cache
from math import gcd
from time import monotonic

enc = """c-pm=%XY&s2t;-D{~z6+Shh4U<8;%k5)lFO0Gsjh;h)dngV+%H9_}|UMeyIrjrALtW|42C`ky<v0t9%rGqhCXN`g4DaIACGW+eQLZL}z=s#T=`L<8Xph3%aPZw!ca9m-t*$E&$Q(!B~r@Hz?_D<NthG!acBB-=NxumC9}lGUS`83UbKpLc23pB=N<fg&;4YpC_`qFamZ>ckz<Ijp9pVsWZ$gp_&0U17VuO%v88r?h$n70vs~=-LAe+tlgZZYE)uuuFs{w>E;|h(eJ@jieyS?H2;Z7*UgMJL}yt2JLZUQWYGaSEf^H+Xo{Be(I@Xz{m<B_K{iiTt#U+a&&`XYFzLr8+fIf$v=J0x2tJS?}Nvd$_3~(5C^HW_qzIR*G<lB3nH{DAxtU@kda)n*qz2EY$H<MTs-Zlw1-mbtP8bp<n@E=>fDXG=BM+|ty06GH83t|UEx+u7V7HgSOT@(*(Kx<_dK7A_kO_(mAbm;rZ0fUx29d8g#K8=ak5=fbD8-#CJMVP7=N8X)K^v8X<WT*Vz#BX&p9~A;)=9KfU&Ea#Q8W+M4v{f2YC;C&MoqTU1Ka9K>Cu&l*Hn(hQQnJd2k5Tx_U+(S-B5D8i~uIcy=fHMpXmHt5E9dmR1$yCDoOwcEzb6uc@}X<_{uA1Yr"""
raw=decompress(b85decode(enc))
H=[tuple(raw[i:i+25]) for i in range(0,len(raw),25)]
assert len(H)==166 and len(set(H))==166
def boundary(x):
    l=tuple(accumulate((0,)+x[4::-1]))[::-1]
    a=[x[5+i*(i+1)//2:5+(i+1)*(i+2)//2] for i in range(6)]
    a[5]+=(0,)
    m=tuple(sum(a[i][j] for i in range(j,6)) for j in range(6))
    v=tuple(l[i]+sum(a[i]) for i in range(6))
    return l,m,v
B=list(map(boundary,H))
def bits(x):
    while x:
        lo=x&-x
        yield lo.bit_length()-1
        x^=lo
def rank(rows,stop=False):
    piv={}
    for v in rows:
        a=v
        for i in range(len(a)):
            if not a[i]:continue
            if i not in piv:
                piv[i]=a;break
            r=piv[i]
            g=gcd(r[i],a[i]);k,t=r[i]//g,a[i]//g
            a=[k*x-t*y for x,y in zip(a,r)]
            g=reduce(gcd,a,0)
            if g>1:a=[x//g for x in a]
        else:
            if stop:return -1
    return len(piv)
C=[l[:5]+m[:5]+v[:5] for l,m,v in B]
walls=[sum(1<<i for i,b in enumerate(B) if b[s][j]==b[s][j+1])
       for s in range(3) for j in range(5)]
faces=[(1<<166)-1]
for wall in walls:faces+= [x&wall for x in faces]
rep={x:m for m,x in reversed(list(enumerate(faces)))}
maximal=[]
for x in sorted(rep,key=int.bit_count,reverse=True):
    if not x or x.bit_count()>25 or any(x&~y==0 for y in maximal):continue
    if rank([H[i] for i in bits(x)],True)>=0:maximal.append(x)
null={x:x.bit_count()-rank([C[i] for i in bits(x)]) for x in maximal}
print("distinct nonzero dominance faces",len(rep)-int(0 in rep),
      "maximal free faces",len(maximal),"by fiber dimension",sorted(Counter(null.values()).items()),flush=True)
# On a free face Z has a unique factorization n in ordinary atoms.
# The q-scaled Hilbert basis is therefore the componentwise-minimal
# nonzero n>=0 satisfying Cn=0 mod q. This computes it directly for
# every q, not by using a width grading or testing a sample of b.
# Faces of fiber dimension <=1 cannot contain a noncollinear base fiber.
interesting=[x for x in maximal if null[x]>=2]
print("relevant maximal masks", [rep[x] for x in interesting][:120],flush=True)

@lru_cache(maxsize=60000)
def fiber(b):
    l,m,v=b
    widths=[v[i]-l[i] for i in range(6)]
    suf=[sum(widths[i:]) for i in range(7)]
    F=[]
    def visit(r,used,prev,rows):
        total=widths[r]
        hi=[min(m[s]-used[s],used[s-1]-used[s] if s else total) for s in range(r+1)]
        lo=[max(0,m[s]-used[s]-suf[r+1]) for s in range(r+1)]
        if sum(hi)<total or sum(lo)>total or any(x>y for x,y in zip(lo,hi)):return
        cap=l[r-1]-l[r] if r else total
        caps=[cap]
        for x in prev:caps.append(caps[-1]+x)
        def fill(s,left,row):
            if len(F)>=4:return
            if s==r+1:
                if left:return
                if r==5:
                    x=tuple(l[j]-l[j+1] for j in range(5))+rows+row[:-1]
                    F.append(x)
                else:
                    n=tuple(used[j]+(row[j] if j<=r else 0) for j in range(6))
                    visit(r+1,n,row,rows+row)
                return
            for y in range(max(lo[s],left-sum(hi[s+1:])),
                           min(hi[s],left-sum(lo[s+1:]),caps[s]-total+left)+1):
                fill(s+1,left-y,row+(y,))
        fill(0,total,())
    visit(0,(0,)*6,(),())
    return tuple(sorted(F))

def generators(face,q):
    I=list(bits(face)); n=len(I)
    order=[q//reduce(gcd,C[i],q) for i in I]
    for j in range(n):yield ((I[j],order[j]),)
    # Row reduce with unit pivots over Z/q. Nonunit residual rows are
    # tested explicitly, so composite q needs no primality assumption.
    M=[[C[i][k]%q for i in I] for k in range(15)]
    piv=[]; free=set(range(n))
    while len(piv)<15:
        k=len(piv)
        p=next(((r,j) for r in range(k,15) for j in sorted(free) if gcd(M[r][j],q)==1),None)
        if p is None:break
        r,j=p;M[k],M[r]=M[r],M[k]
        inv=pow(M[k][j],-1,q);M[k]=[(a*inv)%q for a in M[k]]
        for r in range(15):
            a=M[r][j]
            if r!=k and a:M[r]=[(b-a*c)%q for b,c in zip(M[r],M[k])]
        piv.append(j);free.remove(j)
    J=sorted(free)
    from itertools import product
    residual=[r for r in M[len(piv):] if any(r)]
    cand=[]
    for values in product(*(range(order[j]) for j in J)):
        if not any(values):continue
        if any(sum(r[j]*z for j,z in zip(J,values))%q for r in residual):continue
        v=[0]*n
        for j,z in zip(J,values):v[j]=z
        for i,j in enumerate(piv):v[j]=-sum(M[i][k]*z for k,z in zip(J,values))%q
        if any(a>=s for a,s in zip(v,order)):continue
        cand.append((sum(v),sum(1<<j for j,z in enumerate(v) if z),tuple(v)))
    minimal=[]
    for _,mask,v in sorted(cand):
        if any(not (m&~mask) and all(t<=v[j] for j,t in a) for m,a in minimal):continue
        a=[(j,v[j]) for j in bits(mask)];minimal.append((mask,a))
        yield tuple((I[j],t) for j,t in a)

def test(t,q):
    z=tuple(sum(c*H[i][s] for i,c in t) for s in range(25))
    bz=boundary(z)
    assert all(v%q==0 for p in bz for v in p)
    b=tuple(tuple(v//q for v in p) for p in bz)
    F=fiber(b)
    assert F
    if len(F)!=3 or all(x+z==2*y for x,y,z in zip(*F)):return len(F),False
    a,bb,c=F
    if not any(all(i*x+j*y+(q-i-j)*w==u for x,y,w,u in zip(a,bb,c,z))
               for i in range(q+1) for j in range(q+1-i)):
        print("COUNTEREXAMPLE q",q,"partitions",b,"base",F,"extra",z,flush=True)
        raise SystemExit
    return 3,True

start=monotonic()
for q in range(2,11):
    seen=set(); hist=Counter(); hits=0; done=0
    for face in interesting:
        for t in generators(face,q):
            if t in seen:continue
            seen.add(t)
            n,ok=test(t,q);hist[n]+=1;hits+=ok
        done+=1
        if monotonic()-start>210:break
    print("q",q,"complete relevant faces",done,"of",len(interesting),
          "distinct scaled generators",len(seen),"H1 capped at 4",sorted(hist.items()),
          "noncollinear tested",hits,"misses",0,flush=True)
    if done<len(interesting) or monotonic()-start>210:break
```
