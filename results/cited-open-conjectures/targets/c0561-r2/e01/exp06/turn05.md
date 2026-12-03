```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter
from time import monotonic

def grid(m):
    return product(*(range(a+1) for a in m))

def weight(m,f):
    return prod(comb(a,x) for a,x in zip(m,f))

def orbit_vc(m,f):
    return sum(min(x,a-x) for a,x in zip(m,f))

# Independently reconstruct the +5 example and compute its actual VC dimension,
# not just the first failing probe. Check every labeled trace on the reported probe.
def audit():
    m=(5,6,6,7)
    U=[f for f in grid(m) if sum(f)==10 and ((f[0]>=1) != (f[1]+f[3]>=6))
       and orbit_vc(m,f)<=7]
    L=[f for f in grid(m) if sum(f)==7 and
       not any(all(x<=y for x,y in zip(f,u)) for u in U)]
    F=U+L
    def cover(s):
        ts=list(grid(s))
        boxes=[]
        for f in F:
            lo=tuple(max(0,x-a+b) for x,a,b in zip(f,m,s))
            hi=tuple(min(x,b) for x,b in zip(f,s))
            b=sum(1<<i for i,t in enumerate(ts)
                  if all(x<=z<=y for x,z,y in zip(lo,t,hi)))
            if b: boxes.append((b,f,lo,hi))
        rem=(1<<len(ts))-1
        used=[]
        while rem:
            b,f,lo,hi=max(boxes,key=lambda row:(row[0]&rem).bit_count())
            if not (b&rem): return None
            rem &= ~b
            used.append((f,lo,hi))
        return used
    s0=(0,0,3,5)
    cert=cover(s0)
    assert cert
    off=[sum(s0[:i]) for i in range(len(m))]
    labeled=0
    for A in range(1<<sum(s0)):
        t=[((A>>o)&((1<<z)-1)).bit_count() for o,z in zip(off,s0)]
        labeled+=any(all(x<=z<=y for x,z,y in zip(lo,t,hi)) for _,lo,hi in cert)
    assert labeled==256
    print("AUDIT: upper and lower orbit counts",len(U),len(L),
          "weights",sum(weight(m,f) for f in U),sum(weight(m,f) for f in L),
          "largest individual VC",max(orbit_vc(m,f) for f in F))
    print("AUDIT: 256 labeled traces on",s0,"covered by (orbit, trace low, trace high)",cert)
    for k in (10,9,8):
        for s in grid(m):
            if sum(s)!=k or not any(all(x<=y for x,y in zip(s,f)) for f in U):
                continue
            c=cover(s)
            if c is not None:
                print("AUDIT: exact VC",k,"shattered probe",s,"cover",c,flush=True)
                return
    raise AssertionError
audit()

# Exhaust all isotone penalties of height <=3 in each finite parameter job.
# Nine-cell job: rank r-p[i,j] on quantile bins of two ordinary counts.
# Marker job: rank r-p[marker pattern,i] on three bins of ordinary count x;
# the two incomparable one-marker profiles are required to cross strictly.
# Isotonicity guarantees Sperner: containment increases total rank strictly,
# whereas it can only decrease the prescribed rank.
rows=list(combinations_with_replacement(range(4),3))
def le(a,b):
    return all(x<=y for x,y in zip(a,b))
nine=[a+b+c for a in rows if a[0]==0 for b in rows if le(a,b)
      for c in rows if le(b,c) and c[-1]>0]
marker=[a+b+c+e for a in rows if a[0]==0 for b in rows if le(a,b)
        for c in rows if le(a,c) and b<c and not le(b,c) and not le(c,b)
        for e in rows if le(b,e) and le(c,e)]
print("normalized nonconstant nine-cell tables",len(nine),
      "strictly crossing marker tables up to marker exchange",len(marker),flush=True)

def bins(a):
    return sorted({(max(1,(a+1)//3),min(a,(2*a+2)//3)),
                   (max(1,a//2),min(a,a//2+1)),
                   (max(1,(a+2)//4),min(a,(3*a+3)//4))})

def experiment(m,d,style):
    n=sum(m)
    V=list(grid(m))
    bits=[1<<i for i in range(len(V))]
    weights=[weight(m,f) for f in V]
    ranks=[sum(f) for f in V]
    bad=sum(b for b,f in zip(bits,V) if orbit_vc(m,f)>d)
    good=((1<<len(V))-1)^bad
    lim=comb(n,d)
    iv={}
    for j,a in enumerate(m):
        eq=[sum(b for b,f in zip(bits,V) if f[j]==x) for x in range(a+1)]
        for lo in range(a+1):
            b=0
            for hi in range(lo,a+1):
                b|=eq[hi]
                iv[j,lo,hi]=b
    def window(s,t):
        b=good
        for j,(a,x,y) in enumerate(zip(m,s,t)):
            b &= iv[j,y,y+a-x]
        return b
    probes=sorted((s for s in V if sum(s)==d+1),key=lambda s:prod(x+1 for x in s))
    windows={}
    def shattered(H):
        for i,s in enumerate(probes):
            if s not in windows:
                ws={window(s,t) for t in grid(s)}
                windows[s]=sorted(ws,key=int.bit_count)
            if all(H&b for b in windows[s]):
                if i: probes.insert(0,probes.pop(i))
                return s
        return None

    hist=Counter()
    seen=set()
    if style=="nine":
        parts=product(bins(m[0]),bins(m[1]))
        tables=nine
        cells=9
    else:
        parts=((u,None) for u in bins(m[0]))
        tables=marker
        cells=12
    for u,v in parts:
        by=[[[0,0] for r in range(n+1)] for h in range(cells)]
        for i,f in enumerate(V):
            bx=int(f[0]>=u[0])+int(f[0]>=u[1])
            if style=="nine":
                byidx=3*bx+int(f[1]>=v[0])+int(f[1]>=v[1])
            else:
                byidx=3*(f[2]+2*f[3])+bx
            entry=by[byidx][ranks[i]]
            entry[0]|=bits[i]
            entry[1]+=weights[i]
        for r in range(d+1,n//2+3):
            lookup=[[cell[r-p] for p in range(4)] for cell in by]
            for p in tables:
                H=size=0
                for cell,z in zip(lookup,p):
                    b,w=cell[z]
                    H|=b
                    size+=w
                if H in seen: continue
                seen.add(H)
                hist["families"]+=1
                if size<=lim: continue
                hist["positive"]+=1
                if H&bad:
                    hist["single"]+=1
                    continue
                s=shattered(H)
                if s is not None:
                    hist["joint"]+=1
                    continue
                F=[f for b,f in zip(bits,V) if H&b]
                assert not any(a!=b and le(a,b) for a in F for b in F)
                assert size==sum(weight(m,f) for f in F)
                cert=[(s,next(t for t in grid(s) if not any(
                    all(y<=x<=y+a-z for x,y,a,z in zip(f,t,m,s)) for f in F))) for s in probes]
                return hist,(m,d,style,u,v,r,p,size,lim,F,cert)
    assert hist["positive"]==hist["single"]+hist["joint"]
    return hist,None

start=monotonic()
tot={"nine":Counter(),"marker":Counter()}
done={"nine":[],"marker":[]}
three=[(7,8,9),(8,9,10),(7,11,13),(9,9,9),(8,10,12),(11,12,13)]
two=[(10,12,1,1),(12,13,1,1),(13,16,1,1),(11,14,1,1),(13,15,1,1),(16,18,1,1)]
hit=None
for gap in (1,3,5):
    for i in range(len(three)):
        for style,m in (("nine",three[i]),("marker",two[i])):
            if monotonic()-start>235: break
            d=sum(m)//2-gap
            h,hit=experiment(m,d,style)
            tot[style].update(h)
            done[style].append((m,d))
            if hit: break
        if hit or monotonic()-start>235: break
    if hit or monotonic()-start>235: break
print("distinct families within each (m,d,style); exact outcomes:")
for style in tot:
    print(style,dict(tot[style]),"completed parameters",done[style])
print("certified positive (capacities,d,style,bins,r,penalty,size,bound,orbits,missing windows):",hit)
```
