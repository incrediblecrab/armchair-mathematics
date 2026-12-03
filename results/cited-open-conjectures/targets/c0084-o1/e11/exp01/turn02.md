```python
from pathlib import Path
from collections import Counter, defaultdict
from math import gcd

run = Path("/tmp/lookup-g2-jbzfnije")
exec((run/"g2.py").read_text())

# Test a possible small representation of the subword automaton's endpoint
# sets. This is only formula discovery; an unbounded recurrence check would
# still be needed even if every sample agreed.
def dual(n,H):
    a,b=n; A,B,C,D=H
    return (a*A+b*C,a*B+b*D)
normals=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in mats})
print("orbit normals",normals)
def hull(ps):
    ps=sorted(set(ps))
    def half(seq):
        st=[]
        for x,y in seq:
            while len(st)>=2:
                (a,b),(c,d)=st[-2:]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                st.pop()
            st.append((x,y))
        return st
    return ps if len(ps)<=1 else half(ps)[:-1]+half(reversed(ps))[:-1]
def area2(H):
    return abs(sum(a*d-b*c for (a,b),(c,d) in zip(H,H[1:]+H[:1])))
def hull_lattice_count(H):
    if len(H)<=1: return len(H)
    B=sum(gcd(abs(a-c),abs(b-d)) for (a,b),(c,d) in zip(H,H[1:]+H[:1]))
    return (area2(H)+B)//2+1
def support(H):
    return tuple(max(a*x+b*y for x,y in H) for a,b in normals)
def orbit_count(sup,H):
    # The orbit polygon contains the hull. Include its entire x projection,
    # even if it protrudes beyond the x projection of the hull.
    verts=[]
    for i,((a,b),v) in enumerate(zip(normals,sup)):
        for (c,d),z in zip(normals[i+1:],sup[i+1:]):
            det=a*d-b*c
            if not det: continue
            X,Y=v*d-z*b,a*z-c*v
            if det<0: X,Y,det=-X,-Y,-det
            if all(A*X+B*Y<=t*det for (A,B),t in zip(normals,sup)):
                verts.append((X//det,-((-X)//det)))
    lo=min(a for a,b in verts); hi=max(b for a,b in verts)
    total=0
    for x in range(lo,hi+1):
        if any(b==0 and a*x>t for (a,b),t in zip(normals,sup)): continue
        U=min((t-a*x)//b for (a,b),t in zip(normals,sup) if b>0)
        D=max(-((a*x-t)//b) for (a,b),t in zip(normals,sup) if b<0)
        total+=max(0,U-D+1)
    return total

N=32
el,ids,L,parent=ball(N)
chartdata=[chart(u) for u in el]
right=[[ids.get(prod(u,g),-1) for g in sim] for u in el]
ideals=[1]
def addletter(J,s):
    K=J
    for i in bits(J):
        j=right[i][s]
        assert j>=0
        K|=1<<j
    return K
hist=Counter()
fstats=Counter()
examples={}
normal_hist=Counter()
supdata={}
for v,w in enumerate(el):
    if v:
        t,s=parent[v]
        ideals.append(addletter(ideals[t],s))
    byh=defaultdict(list); bychart=defaultdict(list)
    for i in bits(ideals[v]):
        x,y,h=el[i]; byh[h].append((x,y))
        p,j,c,d=chartdata[i]; bychart[p,j].append((c,d))
    for h,ps in byh.items():
        H=hull(ps); hc=hull_lattice_count(H); n=len(ps)
        hist["global sets"]+=1
        if hc!=n:
            hist["global nonconvex"]+=1
            if "hole" not in examples:
                examples["hole"]=(word(w),h,H,sorted(ps))
        sup=support(H)
        supdata[chartdata[v],h]=sup
        # Non-orbit normals on the integer hull can result JUST from rounding
        # intersections of halfplanes; test the integer points, not the slopes.
        exotic=False
        for (a,b),(c,d) in zip(H,H[1:]+H[:1]):
            g=gcd(abs(c-a),abs(d-b))
            if g:
                nrm=((d-b)//g,(a-c)//g)
                normal_hist[nrm]+=1
                if nrm not in normals: exotic=True
        if exotic or len(H)<=2:
            oc=orbit_count(sup,H)
        else:
            oc=hc
        assert oc>=hc>=n
        if oc!=n:
            hist["global orbit mismatch"]+=1
            if "orbit mismatch" not in examples:
                examples["orbit mismatch"]=(word(w),h,H,n,hc,oc)
    for (p,j),ps in bychart.items():
        H=hull(ps); hc=hull_lattice_count(H); n=len(ps)
        fstats["chart sets"]+=1
        fstats["chart nonconvex"]+=hc!=n
        C=max(2*c+d for c,d in H)
        D=max(3*c+2*d for c,d in H)
        total=sum(max(0,1+min(C-2*c,(D-3*c)//2)) for c in range(C//2+1))
        assert total>=hc>=n
        if total!=n:
            fstats["chart dominance box mismatch"]+=1
            if "chart mismatch" not in examples:
                examples["chart mismatch"]=(word(w),p,j,C,D,H,sorted(ps))
print("N, tops, raw endpoint sets:",N,len(el),dict(hist))
print("dominant bottom charts:",dict(fstats))
print("first examples:",examples)
print("other edge normals:",{k:v for k,v in normal_hist.items() if k not in normals})

# Measure stabilization of the support-function recurrences. The leading
# vector is the support of the finite orbit of the top translation.
slopes=[tuple(max(a*x+b*y for x,y in (av(H,v) for H in mats)) for a,b in normals)
        for v in ((1,0),(0,1))]
stats=Counter()
for ((p,j,a,b),h),sup in supdata.items():
    for step,(da,db) in enumerate(((1,0),(0,1))):
        k=((p,j,a+da,b+db),h)
        if k not in supdata: continue
        diff=tuple(v-u for u,v in zip(sup,supdata[k]))
        stats[step,min((a,b)[step],3),diff==slopes[step]]+=1
print("support slope transitions (axis, clipped old parameter, agrees):",dict(sorted(stats.items())))
```
