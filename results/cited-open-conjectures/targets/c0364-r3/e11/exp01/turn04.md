```python
import base64, json, zlib
from collections import Counter
from functools import reduce
from itertools import accumulate
from math import gcd
import numpy as np

blob = """c-nPWZLT9J47|(x4N`1qlI&GR?<A|e`{ECb4IV|Bd8yDC+f~)(-yg)*e*XFMr#_{QQn6GhqX3pq>A!{HUa&yv6TvbRLxS4``ds}na2QrmK>GI9^>ZTuy9IJ_D1c(~R|SX0o`?k>?mSi3eJphC8XL-Me&&D3pVz|Z;g@_S^x_8^Z%7+}U`-w*oc<7yo}@Js0SUtUS4G~1o{H$;O*YzQ7~t)3p&;QaxcI=QWQcw|G0l5nQqHvw<>(dt*)il(8-uNA0H09XNv={7IBexcyQS`u?3|+%btgI2;rB_U3)&^=kB43oh51)MvEhq=_3havWYe&n=qxBb_|<LdWOg0DzvTxT8u5F15{5qsnV*cz&&^u`zapIz)P;2{<~|v7!OCzzsKhl0J(nA=h_t1Jy(lL(6`zcX&)Fpb#|D*o6m@<Jks7CRv*fi%vLb;%)u-sOmE*>ClHyZm$%Q8K->++<(B!#jB4{l7BauZ3yCzSOGRO3Z3AAquTo8U_{FCE)Hf+?>feOtX5GVdnG^T39MO6xc2`wv%{~9d`{A64m87;?2%fbARgE;3UP~CW2?>f;zV01QH!TauZUat7zyle;J$hfg~nKA!>%;L70Uc35H-<US_!mJ90ji8dvKdXX)S_Oz$i@NEFZdfD25a-024D+v<nlMol6C~Ix1Rpi!Y#&|1>AQbIuB`?<)F1@MgW&9SeR(O>Zql=%Icdub@_jknZhdH#wm!5}S|18io%eKaavaoA$xC;2Pr=YV!(8{O_rjyiflLtWEnp{^p3?`d@s8S{jPpYZ6bOE~FnMkJu7kZe7?%dWw^<EqC4En<v8C47w1ss<!>rq_%yJd=F7a47M}{7Rgw!t~^-C?PBV<I+wcou|(Uv-SOP&0ix$~SO%$>m-q?#s(X2Pu7GRJP2W4~{Am2+I?{JqT?+!$elgqtjuHM_|o4iZs!GDw_~cnX|z1pdX&ZsY6GVZl7EUUSGuoiE5D2*~FMakN-|_$~G5jj07QwP2<T%ym(R=fOgIs+NAM<#koSMv;CFDEdxMXzl%*s5-5BQ<WF<xCDFbWw;-+Fi>?aTH{4)!gRbius9tzsTSYb9Q{Y8iIHid-xG)HIBu%rIdZIvnckyDg1(Et#P#!L#_#g*;?f&jxCZHMt>4(vN<Xo%Zrqw;)kIOPyIxB`ysmZiycOyNaB1=Y<5h8_>TQWo^#&LQ9|!}Ay{ukwY7zDIOnv><8HfjazL5)lRAgWt{onsO4`f^"""
facets = json.loads(zlib.decompress(base64.b85decode(blob)))
known = {
    "2233":"42222122 51332222 52231222",
    "2323":"42221222 42222121",
    "2332":"42221221",
    "3223":"42221221 42222222 53132222",
    "3232":"42221212 42222221",
    "3322":"42222212 53222221 53312222",
}
D = 9
E = [tuple(int(i==j) for j in range(D)) for i in range(D)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def lattice(x,w):
    s,r = divmod(dot(x[:8],w),10)
    assert r==0
    return (s,x[4]-2*x[0],*(x[j] for j in (1,2,3,5,6,7)),x[8])

def normal(a,w):
    # Image gcd on an explicit basis of the size-balance lattice.
    q = a[0]+2*a[4]
    u = reduce(gcd,[10*q,2*a[0]+5*a[4],*(a[j]-w[j]*q for j in (1,2,3,5,6,7))])
    return (*a,-abs(u))

def extreme(A,w):
    rs = {e:511^(1<<i) for i,e in enumerate(E)}
    remain = list(A)
    bit = 512
    while remain:
        def score(row):
            h = [dot(row,x) for x in rs]
            return sum(v>0 for v in h)*sum(v<0 for v in h)
        a = min(remain,key=score)
        remain.remove(a)
        h = {x:dot(a,x) for x in rs}
        pos = [x for x in rs if h[x]>0]
        neg = [x for x in rs if h[x]<0]
        new = {x:m if h[x]>0 else m|bit for x,m in rs.items() if h[x]>=0}
        masks = list(rs.values())
        for x in pos:
            for y in neg:
                m = rs[x]&rs[y]
                if m.bit_count()<D-2 or sum(v&m==m for v in masks)!=2:
                    continue
                z = tuple(h[x]*b-h[y]*a0 for a0,b in zip(x,y))
                d = reduce(gcd,z)
                z = tuple(v//d for v in z)
                assert z not in new
                new[z]=m|bit
        rs=new
        bit<<=1
    out=[]
    for x in sorted(rs):
        k=10//gcd(dot(x[:8],w),10)
        y=tuple(k*a for a in x)
        assert reduce(gcd,lattice(y,w))==1 and all(dot(f,y)>=0 for f in A)
        out.append(y)
    return out

def triangulate(rays, rows):
    faces={sum(1<<i for i,x in enumerate(rays) if dot(a,x)==0) for a in rows}
    def indices(mask):
        while mask:
            i=mask & -mask
            yield i.bit_length()-1
            mask-=i
    def rec(J,k):
        if J.bit_count()==k:
            yield tuple(indices(J))
            return
        subs=sorted({f&J for f in faces if f&J and f&J!=J},
                    key=lambda f:(-f.bit_count(),f))
        fs=[]
        for f in subs:
            if not any(f&h==f for h in fs):
                fs.append(f)
        i=max(indices(J),key=lambda j:sum((f>>j)&1 for f in fs))
        for f in fs:
            if not f>>i&1:
                for s in rec(f,k-1):
                    yield (i,*s)
    yield from rec((1<<len(rays))-1,D)

def detabs(cols):
    a=[list(r) for r in cols]
    den=1
    for j in range(D-1):
        p=next(i for i in range(j,D) if a[i][j])
        a[j],a[p]=a[p],a[j]
        b=a[j]
        for i in range(j+1,D):
            r=a[i]
            for k in range(j+1,D):
                r[k]=(r[k]*b[j]-r[j]*b[k])//den
        den=b[j]
    return abs(a[-1][-1])

def dependency(W,p):
    base={}
    for j,v in enumerate(W):
        v=[x%p for x in v]
        a=list(E[j])
        for i in range(D):
            s=v[i]
            if not s:
                continue
            if i not in base:
                z=pow(s,-1,p)
                base[i]=([z*x%p for x in v],[z*x%p for x in a])
                break
            b,c=base[i]
            v=[(x-s*y)%p for x,y in zip(v,b)]
            a=[(x-s*y)%p for x,y in zip(a,c)]
        else:
            assert a[j]==1
            return j,a
    raise AssertionError("determinant not divisible by p")

def group(cols,d):
    # Enlarge the column lattice by index p at each step. The stored
    # cosets are barycentric numerators modulo the original determinant.
    W=list(cols)
    C=[tuple(d*x for x in e) for e in E]
    steps=[]
    n=d
    while n>1:
        p=2
        while n%p:
            p+=1
        j,a=dependency(W,p)
        for B in (W,C):
            b=[dot(a,col) for col in zip(*B)]
            assert all(x%p==0 for x in b)
            B[j]=tuple(x//p for x in b)
        steps.append((p,np.array(C[j],dtype=np.int64)%d))
        n//=p
    G=np.zeros((1,D),dtype=np.int64)
    for p,b in steps:
        G=np.concatenate([(G+i*b)%d for i in range(p)])
    assert len(G)==d
    return G[1:]

full={}
for label,A in sorted(facets.items()):
    w=(5,*list(accumulate(map(int,label)))[:-1],-2,-4,-6,-8)
    rows=[normal(a,w) for a in A]
    rays=extreme(rows,w)
    L=[lattice(x,w) for x in rays]
    ss=[(s,detabs([L[i] for i in s])) for s in triangulate(rays,[*rows,*E])]
    hist=Counter(d for _,d in ss)
    total=sum(hist[d]*d for d in hist)
    print(label,"rays",len(rays),"simplices",len(ss),"lattice indices",sorted(hist.items()),
          "total parallelepiped points with overlaps",total,flush=True)
    if total>1500000:
        print("Deferring large fundamental-parallelepiped enumeration",flush=True)
        continue
    candidates=set(rays)
    for s,d in ss:
        if d==1:
            continue
        r=np.array([rays[i] for i in s],dtype=np.int64)
        assert D*d*int(r.max()) < 2**62
        Z=group([L[i] for i in s],d)@r
        assert np.all(Z%d==0)
        candidates.update(map(tuple,(Z//d).tolist()))
    hb=[]
    slacks=[]
    for x in sorted(candidates,key=lambda x:(sum(x),x)):
        f=tuple(dot(a,x) for a in rows)+(x[-1],)
        assert min(f)>=0 and dot(x[:8],w)%10==0 and sum(x)>0
        if not any(all(a<=b for a,b in zip(y,f)) for y in slacks):
            hb.append(x)
            slacks.append(f)
    h1={x[:8] for x in hb if x[-1]==1}
    assert h1=={tuple(map(int,s)) for s in known[label].split()}
    full[label]=sorted(hb,key=lambda x:(x[-1],x))
    print(label,"candidates",len(candidates),"full Hilbert basis by height",
          sorted(Counter(x[-1] for x in hb).items()),flush=True)
print("Full bases, vectors (eight gaps,t), zlib/base85 JSON:",
      base64.b85encode(zlib.compress(json.dumps(full,separators=(',',':')).encode(),9)).decode())
```
