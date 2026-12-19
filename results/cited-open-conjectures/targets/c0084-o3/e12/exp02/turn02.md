```python
from pathlib import Path
import tempfile

base = Path("g2lookup_3a0ep1ng.py")
exec(base.read_text())
extra = r'''
def audit(C,H,D,Xs,originals,seen,stats,examples,maxcut=2):
    # D must be upward closed within I_H. Each bit represents a distinct cut top.
    R,down,up,cov=graph(C,D)
    V=[product(C,r) for r in R]
    n=len(R); L=len(H); cuts=[]; levels=[0]*(maxcut+1)
    M=[0]*n
    for j in reversed(range(n)):
        dep=L-len(R[j])
        if dep<=maxcut and V[j] not in seen:
            seen.add(V[j])
            b=1<<len(cuts); cuts.append(j); levels[dep]|=b
            M[j]|=b
        for k in cov[j]: M[k]|=M[j]
    for dep,mask in enumerate(levels):
        stats['tops',dep]+=mask.bit_count()
    if not cuts: return
    pos=[0]*n; above=[0]*n
    @cache
    def orig(j):
        return product(A,R[j]) in originals
    def degree(j,b):
        return len(R[j])+sum(bool(M[k]&b) for k in up[j])
    for j in reversed(range(n)):
        m=M[j]
        if not m: continue
        layers=[]; detect={}; any_orig=0; higher=0
        target=V[j] in Xs
        for k in up[j]:
            v=M[k]
            if not v: continue
            # Bit-sliced exact count of upward neighbors, independently per cut.
            p=0
            while v:
                if p==len(layers):
                    layers.append(v); break
                old=layers[p]; layers[p]=old^v; v&=old; p+=1
            rise=len(R[k])-len(R[j])
            if rise==1: higher|=above[k]
            if pos[k]:
                detect[rise]=detect.get(rise,0)|pos[k]
                if target and orig(k): any_orig|=pos[k]
        for dep,level in enumerate(levels):
            mm=level&m
            if not mm: continue
            wanted=L-dep-len(R[j])
            eq=mm; less=0
            for p in reversed(range(max(len(layers),wanted.bit_length()))):
                digit=layers[p] if p<len(layers) else 0
                if wanted>>p&1:
                    less|=eq&~digit; eq&=digit
                else:
                    eq&=~digit
            assert not less
            positive=mm^eq; pos[j]|=positive
            above[j]|=positive|(higher&mm)
            regular=eq&~higher; remain=eq&higher
            for scope in (('all','lift') if target else ('all',)):
                stats[scope,dep,'positive']+=positive.bit_count()
                stats[scope,dep,'regular']+=regular.bit_count()
            if target:
                stats['original',dep,'survives']+=(remain&any_orig).bit_count()
                stats['original',dep,'neither']+=(remain&~any_orig).bit_count()
            for rise,flags in sorted(detect.items()):
                got=remain&flags
                if not got: continue
                for scope in (('all','lift') if target else ('all',)):
                    stats[scope,dep,'rise'+str(rise)]+=got.bit_count()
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
                raise RuntimeError("counterexample")
    orig.cache_clear()

def affine_detectors(H,X):
    R,down,up,cov=graph(A,interval(A,H,X))
    return {product(A,R[k]) for k in up[0] if len(R[k])+len(up[k])>len(H)}
'''
f=tempfile.NamedTemporaryFile(mode='w',prefix='g2audit_',suffix='.py',dir='.',delete=False)
with f: f.write(base.read_text()+extra)
print("Audit module:",Path(f.name).name,flush=True)
exec(extra)
od=affine_detectors(h,x)
for m in triangles:
    C=cart(m); Hs=lifts(C,h); Xs=lifts(C,x)
    seen=set(); stats=Counter(); ex={}
    for i,H in enumerate(Hs.values(),1):
        D=interval(C,H,b'')
        audit(C,H,D,Xs,od,seen,stats,ex)
        if i==1 or i%4==0:
            print(m,"short parents",i,"last |I_H|",len(D),"distinct tops",len(seen),flush=True)
    for dep in range(3):
        print(m,"depth",dep,"tops",stats['tops',dep],
              {s:{key[2]:v for key,v in stats.items() if len(key)==3 and key[:2]==(s,dep)}
               for s in ('all','lift','original')},flush=True)
    print("sample short profiles",list(sorted(ex.items()))[:4],flush=True)
```
