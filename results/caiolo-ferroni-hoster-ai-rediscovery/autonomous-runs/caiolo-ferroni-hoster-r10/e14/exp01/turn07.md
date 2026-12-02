```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import sympy as sp

def build(q,n,kind):
    m=q*q; d=n-1; s=d-2*m; f=s-(q+1)
    assert q in (2,3,5) and f>=0
    e=1<<d; R=((1<<s)-1)<<(2*m); A=(1<<m)-1
    cover={R|A,R|(A<<m)}
    join=lambda i,j: (1<<i)|(1<<(m+j))
    L={join(i,i) for i in range(m)} if kind=="full" else {join(0,0)}
    oldlines={R}|{join(i,j) for i in range(m) for j in range(m)}
    oldplanes=set(cover); groups=[]
    for t in range(s):
        z=1<<(2*m+t); part={}
        for i in range(m):
            x,y=divmod(i,q)
            c=(y-t*x)%q if t<q else x if t==q else i
            part[c]=part.get(c,0)|(1<<i)
        if t<=q:
            groups.append([i for i in range(1,m) if part[0]>>i&1])
        for a in part.values():
            oldlines.update((z|a,z|(a<<m)))
            for b in part.values(): oldplanes.add(z|a|(b<<m))
    Y=[]
    if kind!="full":
        for v in range(1,q+1):
            for h in range(q-1):
                c=(v-1)*(q-1)+h
                if c>=f: continue
                z=1<<(2*m+q+1+c)
                Y.extend(z|join(groups[a][j],groups[(a+v)%(q+1)][(j+h)%(q-1)])
                         for a in range(q+1) for j in range(q-1))
        assert 0<=kind<=len(Y)
        Y=Y[:kind]
    F=set(Y)|{p for p in oldplanes if any(l&p==l for l in L)}
    assert F<=oldplanes and not F&cover
    assert all(not(l&k) and any((l|k)&p==(l|k) for p in F) for l,k in combinations(L,2))
    assert all(p&l in (0,l) for l in L for p in F)
    assert all((p&v).bit_count()<2 or (p&v) in L for p,v in combinations(F,2))
    ls={l|(e if l in L else 0) for l in oldlines}
    ls.update(e|(1<<i) for i in range(d) if all(not(l>>i&1) for l in L))
    ps={p|(e if p in F else 0) for p in oldplanes}
    ps.update(e|l for l in oldlines if all(l&p!=l for p in F))
    assert not any((p|v)==2*e-1 for p in ps if p.bit_count()*2>=n for v in ps)
    return ls,ps

def actual(n,ls,ps):
    E=(1<<n)-1
    masks=[0]+[1<<i for i in range(n)]+sorted(ls)+sorted(ps)+[E]
    rk=[0]+[1]*n+[2]*len(ls)+[3]*len(ps)+[4]
    size=[u.bit_count() for u in masks]
    level=[[i for i,k in enumerate(rk) if k==j] for j in range(5)]
    ix={u:i for i,u in enumerate(masks)}
    assert len(ix)==len(masks)
    T=ix[E]; down=[set() for _ in masks]
    line={}
    for i in level[2]:
        pts=[v for v in level[1] if masks[i]&masks[v]]
        down[i].update([0,*pts])
        for a,b in combinations(pts,2):
            assert (a,b) not in line
            line[a,b]=i
    assert len(line)==comb(n,2)
    for i in level[1]: down[i].add(0)
    for i in level[3]:
        pts=[v for v in level[1] if masks[i]&masks[v]]
        down[i].update([0,*pts])
        down[i].update(line[ab] for ab in combinations(pts,2))
    down[T]=set(range(T))
    up=[{i} for i in range(T+1)]
    for i,below in enumerate(down):
        for j in below: up[j].add(i)

    # In the actual contraction N/F, A[G] counts all subsets spanning G/F
    # by size; C[G] counts the cyclic spanning subsets. Every subset is
    # uniquely its cyclic core plus a basis of the remaining rank gain.
    nb=n+2; base=1<<nb; mask=base-1
    powers=[(1+base)**j for j in range(n+1)]
    bases=[{} for _ in masks]; csup=[{} for _ in masks]
    for F in range(T,-1,-1):
        ap={}; cp=csup[F]
        for G in sorted(up[F]):
            k=rk[G]-rk[F]
            within=down[G]&up[F]
            a=powers[size[G]-size[F]]-sum(ap[J] for J in within)
            ap[G]=a
            bases[G][F]=(a>>(nb*k))&mask
            c=a-sum((bases[G][J]*cp[J])<<(nb*(rk[G]-rk[J]))
                    for J in within if J in cp)
            assert c>=0
            if c: cp[G]=c

    counts=[]
    for F in range(T+1):
        c=csup[0].get(F,0)
        counts.append({w:v for w in range(size[F]+1) if (v:=(c>>(nb*w))&mask)})
    assert counts[T][n]==1 and counts[0]=={0:1}
    nf=sum(sum(row.values()) for row in counts)
    classes=sum(map(len,counts))

    # Sum DH*=V over actual dual flats whose complementary cyclic set U
    # has closure G and size t. For fixed cyclic W of size w spanning F,
    # its U-superset counts are (1+z)^(|F|-w) C[F,G](z), by contraction.
    # This is an exact triangular solve, not the flag-incidence fit.
    bits=factorial(n).bit_length()+n+2; B=1<<bits
    acc=[[0]*(size[G]+1) for G in range(T+1)]
    for F,countsF in enumerate(counts):
        if not countsF: continue
        dest=[(G,c) for G,c in csup[F].items() if counts[G]]
        for w,multiplicity in countsF.items():
            d=w-rk[F]
            s,rem=divmod(acc[F][w],B-1)
            assert not rem
            h=multiplicity*((-B)**d)-s
            for G,c in dest:
                cc=c*powers[size[F]-w]
                while cc:
                    offset=((cc&-cc).bit_length()-1)//nb
                    count=(cc>>(nb*offset))&mask
                    cc-=count<<(nb*offset)
                    t=w+offset
                    if F==G and t==w: continue
                    u=t-rk[G]-d
                    assert u>0 and t in counts[G]
                    v=count*h
                    term=(v<<(bits*(u+1)))-v
                    acc[G][t]+= -term if u%2 else term
    r=n-4; H=[]
    for _ in range(r):
        H.append(h&(B-1)); h>>=bits
    assert h==0 and H==H[::-1]
    return nf,classes,tuple(H)

def gamma(H):
    d=len(H)-1; g=[]
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def uniform(n):
    r=n-4; H=[comb(n-1,r-1)]+[0]*(r-1); A=[1]
    for j in range(r-1):
        w=comb(n,j)*comb(n-j-1,r-j-1)
        for i,a in enumerate(A):
            for k in range(1,r-j): H[i+k]+=w*a
        if j: A=[(i+1)*(A[i] if i<len(A) else 0)+(j-i+1)*(A[i-1] if i else 0)
                 for i in range(j+1)]
    return gamma(H)

def sturm(H):
    x=sp.Symbol("x")
    a=sp.Poly.from_list(list(H[::-1]),x,domain=sp.ZZ)
    b=a.diff(); seq=[a,b]
    while b.degree()>0:
        k=a.degree()-b.degree()+1
        c=a.prem(b)
        if c.is_zero: break
        c=c.primitive()[1]
        if k%2==0 or b.LC()>0: c=-c
        seq.append(c); a,b=b,c
    def var(v):
        s=[p>0 for p in v if p!=0]
        return sum(x!=y for x,y in zip(s,s[1:]))
    vminus=var([p.LC()*(-1)**p.degree() for p in seq])
    vzero=var([p.TC() for p in seq]); vplus=var([p.LC() for p in seq])
    return seq[0].degree()-seq[-1].degree(),(vminus,vzero,vplus)

def val(g,x):
    z=0
    for v in g[::-1]: z=z*x+v
    return z

q=5; n=60
for q0,n0,kind in ((2,12,"full"),(5,60,"full"),(5,60,0),(5,60,72)):
    ls,ps=build(q0,n0,kind)
    nf,c,H=actual(n0,ls,ps)
    g=gamma(H); sf,variations=sturm(H)
    print("q,n,cut",q0,n0,kind,"actual line/plane counts",len(ls),len(ps),
          "actual dual flats",nf,"nonempty closure-size classes",c,
          "square-free H degree",sf,"Sturm variations (-inf,0,+inf)",variations,
          "Gamma constant,leading",g[0],g[-1],flush=True)
    if n0==12:
        assert H==(156,22670,299715,966540,966540,299715,22670,156)
    else:
        z=Fraction(val(g,-2),val(uniform(n0),-2))
        print("  Gamma(-2)/uniform Gamma(-2)",z,flush=True)
        if kind=="full":
            assert z==Fraction(-6755493445493755276988424026632306303405302255965041252552438789689362313877,
                                12330994994040802602036416604810921636013128777147404074891893125308532126750)
        if variations[0]-variations[1]<sf:
            print("STRICT DEFICIT: H ascending",H,flush=True)
            break
```
