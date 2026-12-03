```python
from collections import Counter
from functools import cache
from time import monotonic

E = (1, 1, 1)
def word(s): return bytes(map(int, s))
def text(r): return ''.join(map(str, r))
def cart(m):
    a,b,c = m
    bonds = {2:(0,0), 3:(-1,-1), 6:(-1,-3), 0:(-2,-2)}
    p,q = bonds[a]; r,s = bonds[b]
    t,u = (-3,-1) if a == 6 else bonds[c]
    return ((2,q,s),(p,2,u),(r,t,2))
def step(C,v,i):
    a,b,c=C[i]; x,y,z=v; k=v[i]
    return (x-a*k,y-b*k,z-c*k)
def product(C,r):
    v=E
    for i in r: v=step(C,v,i)
    return v
def le(C,v,r):
    for i in reversed(r):
        if v[i]<0: v=step(C,v,i)
    return v==E

A=cart((2,3,6))
def lifts(C,r):
    @cache
    def rec(v):
        if v==E: return {E:b''}
        out={}
        for i,k in enumerate(v):
            if k<0:
                for p,R in rec(step(A,v,i)).items():
                    assert p[i]>0
                    out.setdefault(step(C,p,i),R+bytes([i]))
        return out
    out=rec(product(A,r))
    rec.cache_clear()
    return out

def full(C,r):
    D={E:b''}
    for i in r:
        s=bytes([i]); extra={}
        for v,p in D.items():
            if v[i]>0:
                u=step(C,v,i)
                if u not in D: extra[u]=p+s
        D.update(extra)
    return D

def graph(C,D):
    items=sorted(D.items(),key=lambda z:(len(z[1]),z[1]))
    V=[v for v,r in items]; R=[r for v,r in items]
    ix={v:j for j,v in enumerate(V)}
    # For r=p*s, its one-letter deletions are p and d*s for each
    # one-letter deletion d of p, even when d*s is not reduced.
    dn=[]; up=[[] for _ in R]; covers=[]
    for j,(v,r) in enumerate(items):
        if not r:
            dn.append([]); covers.append([]); continue
        i=r[-1]; q=ix[step(C,v,i)]
        ds=[q]+[ix[step(C,V[k],i)] for k in dn[q]]
        assert len(ds)==len(r)==len(set(ds)) and max(ds)<j
        if j%251==0:
            assert {V[k] for k in ds}=={
                product(C,r[:t]+r[t+1:]) for t in range(len(r))}
        dn.append(ds)
        covers.append([k for k in ds if len(R[k])+1==len(r)])
        for k in ds: up[k].append(j)
    return R,V,up,covers

h=word('1212012120121201212012121')
x=word('201201201201201212')
Hlong=word('01212'*9+'1')
Xlong=word('212'+'012'*11)
od={product(A,word(s)) for s in
    ('121201212021201210212','212021201212012120121')}
triangles=[(2,6,6),(2,0,6),(6,3,6)]

def audit(C,H,Xs,seen,stats,examples):
    R,V,up,cov=graph(C,full(C,H))
    n=len(R); L=len(H); cuts=[]; levels=[0]*3
    M=[0]*n
    for j in reversed(range(n)):
        dep=L-len(R[j])
        if dep<=2 and V[j] not in seen:
            seen.add(V[j])
            b=1<<len(cuts); cuts.append(j); levels[dep]|=b
            M[j]|=b
        for k in cov[j]: M[k]|=M[j]
    for dep,mask in enumerate(levels):
        stats['tops',dep]+=mask.bit_count()
    pos=[0]*n; above=[0]*n
    def degree(j,b):
        return len(R[j])+sum(bool(M[k]&b) for k in up[j])
    aff=[None]*n
    for j in reversed(range(n)):
        m=M[j]
        if not m: continue
        layers=[]; detect={}; any_orig=0; higher=0
        target=V[j] in Xs
        for k in up[j]:
            v=M[k]
            if not v: continue
            # Binary addition in parallel over cut tops.
            p=0
            while v:
                if p==len(layers):
                    layers.append(v); break
                old=layers[p]; layers[p]=old^v; v&=old; p+=1
            rise=len(R[k])-len(R[j])
            if rise==1: higher|=above[k]
            if pos[k]:
                detect[rise]=detect.get(rise,0)|pos[k]
                if target:
                    if aff[k] is None: aff[k]=product(A,R[k])
                    if aff[k] in od: any_orig|=pos[k]
        for dep,level in enumerate(levels):
            mm=level&m
            if not mm: continue
            wanted=L-dep-len(R[j])
            eq=mm; less=0
            for p in reversed(range(max(len(layers),wanted.bit_length()))):
                digit=layers[p] if p<len(layers) else 0
                if wanted>>p&1:
                    less|=eq&~digit; eq&=digit
                else: eq&=~digit
            assert not less
            positive=mm^eq; pos[j]|=positive
            above[j]|=positive|(higher&mm)
            regular=eq&~higher; remain=eq&higher
            for scope in (('all','lift') if target else ('all',)):
                stats[scope,dep,'positive']+=positive.bit_count()
                stats[scope,dep,'regular']+=regular.bit_count()
            if target:
                stats['detectors',dep,'original']+=(remain&any_orig).bit_count()
                stats['detectors',dep,'neither']+=(remain&~any_orig).bit_count()
            for rise,flags in sorted(detect.items()):
                got=remain&flags
                if not got: continue
                for scope in (('all','lift') if target else ('all',)):
                    stats[scope,dep,rise]+=got.bit_count()
                if target and (rise>=3 or got&~any_orig):
                    key=(dep,rise,bool(got&~any_orig))
                    if key not in examples:
                        choices=got&~any_orig if got&~any_orig else got
                        b=choices&-choices; top=cuts[b.bit_length()-1]
                        examples[key]=(text(R[top]),text(R[j]),sorted(Counter(
                            (len(R[k])-len(R[j]),degree(k,b)) for k in up[j] if M[k]&b
                        ).items()))
                remain&=~got
            if remain:
                b=remain&-remain; top=cuts[b.bit_length()-1]; k=j
                while not (pos[k]&b):
                    k=next(u for u in up[k] if len(R[u])==len(R[k])+1 and above[u]&b)
                print("HIT top, base, positive z:",text(R[top]),text(R[j]),text(R[k]),
                      "degrees:",degree(j,b),degree(k,b),"all neighbors:",
                      [(text(R[u]),degree(u,b)) for u in up[j] if M[u]&b],flush=True)
                raise SystemExit
    return n

start=monotonic()
for m in triangles:
    C=cart(m); Hs=lifts(C,h); Xs=lifts(C,x)
    seen=set(); stats=Counter(); ex={}
    for i,H in enumerate(Hs.values(),1):
        size=audit(C,H,Xs,seen,stats,ex)
        if i==1 or i%4==0:
            print(m,"short parents",i,"last |I_H|",size,"distinct tops",len(seen),
                  "seconds",round(monotonic()-start,1),flush=True)
    for dep in range(3):
        print(m,"depth",dep,"tops",stats['tops',dep],
              {s:{key[2]:v for key,v in stats.items() if len(key)==3 and key[:2]==(s,dep)}
               for s in ('all','lift','detectors')},flush=True)
    print("sample short profiles (depth,min rise,neither original detects):",
          list(sorted(ex.items()))[:6],flush=True)

C=cart((6,3,6))
XL=lifts(C,Xlong)
good=[r for v,r in XL.items() if le(C,v,Hlong)]
print("long unchanged parent: total and comparable length-preserving base lifts",
      len(XL),len(good),"examples",[text(r) for r in good[:3]],flush=True)
```
