```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd

# Self-contained: no files from earlier runs.
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; c,d=mv(F[h],(c,d))
    return x+c,y+d,mt[h][j]
def chart(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    for p,P in enumerate(F):
        Q=inv(P); X,Y=mv(Q,(12*x+c,12*y+d))
        if min(X,Y)>0: break
    h=fi[mm(Q,F[j])]; C,D=mv(F[h],(1,1)); X,Y=mv(Q,(x,y))
    return p,h,X-int(C<0),Y-int(D<0)
N=36
el=[(0,0,0)]; ids={el[0]:0}; L=[0]; par=[None]; words=['']
for i,u in enumerate(el):
    if L[i]==N: break
    for s in range(3):
        v=step(u,s)
        if v not in ids:
            ids[v]=len(el); el.append(v); L.append(L[i]+1)
            par.append((i,s)); words.append(words[i]+str(s))
right=[[ids.get(step(u,s),-1) for s in range(3)] for u in el]
ch=[chart(u) for u in el]
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v

def dual(n,H):
    a,b=n; A,B,C,D=H
    return a*A+b*C,a*B+b*D
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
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
def hc(H):
    if len(H)<=1: return len(H)
    edges=list(zip(H,H[1:]+H[:1]))
    area=abs(sum(a*d-b*c for (a,b),(c,d) in edges))
    boundary=sum(gcd(abs(a-c),abs(b-d)) for (a,b),(c,d) in edges)
    return (area+boundary)//2+1
@lru_cache(None)
def orbit_count(sup):
    verts=[]
    for i,((a,b),v) in enumerate(zip(ns,sup)):
        for (c,d),z in zip(ns[i+1:],sup[i+1:]):
            det=a*d-b*c
            if not det: continue
            X,Y=v*d-z*b,a*z-c*v
            if det<0: X,Y,det=-X,-Y,-det
            if all(A*X+B*Y<=t*det for (A,B),t in zip(ns,sup)):
                verts.append((X//det,-((-X)//det)))
    total=0
    for x in range(min(a for a,b in verts),max(b for a,b in verts)+1):
        if any(b==0 and a*x>t for (a,b),t in zip(ns,sup)): continue
        U=min((t-a*x)//b for (a,b),t in zip(ns,sup) if b>0)
        D=max(-((a*x-t)//b) for (a,b),t in zip(ns,sup) if b<0)
        total+=max(0,U-D+1)
    return total

hist=Counter(); ex={}; slopes=Counter(); supdata={}; normals=Counter()
misspattern=Counter(); densex=Counter()
ideals=[1]
for v,w in enumerate(el):
    if v:
        t,s=par[v]; K=ideals[t]
        for j in bits(ideals[t]):
            i=right[j][s]; assert i>=0; K|=1<<i
        ideals.append(K)
    byh=defaultdict(list); bychart=defaultdict(set)
    for i in bits(ideals[v]):
        x,y,h=el[i]; byh[h].append((x,y))
        p,j,c,d=ch[i]; bychart[p,j].add((c,d))
    for h,ps in byh.items():
        H=hull(ps); n=len(ps); hn=hc(H)
        hist['global nonempty']+=1
        if hn!=n:
            hist['global lattice hull misses']+=1
            ex.setdefault('hull',(words[v],h,H,n,hn))
        sup=tuple(max(a*x+b*y for x,y in H) for a,b in ns)
        supdata[ch[v],h]=sup
        exotic=len(H)<=2
        for (a,b),(c,d) in zip(H,H[1:]+H[:1]):
            g=gcd(abs(c-a),abs(d-b))
            if g:
                nrm=((d-b)//g,(a-c)//g)
                normals[nrm]+=1
                if nrm not in ns: exotic=True
        on=orbit_count(sup) if exotic else hn
        assert on>=hn>=n
        if on!=n:
            hist['global orbit polygon misses']+=1
            ex.setdefault('orbit',(words[v],h,H,n,hn,on))
    for key,ps in bychart.items():
        hist['chamber nonempty']+=1
        C=max(2*c+d for c,d in ps); D=max(3*c+2*d for c,d in ps)
        sq={(c,d) for c in range(C//2+1)
                  for d in range(1+min(C-2*c,(D-3*c)//2))}
        assert ps<=sq
        if ps!=sq:
            hist['chamber two-bound misses']+=1
            missing=sq-ps
            ex.setdefault('chamber',(words[v],key,C,D,sorted(ps),sorted(missing)))
            for c,d in missing:
                misspattern[C-2*c-d,D-3*c-2*d]+=1
                if any(2*a+b>=2*c+d and 3*a+2*b>=3*c+2*d for a,b in ps):
                    hist['absent points dominated by present point']+=1
        densex[len(sq)-len(ps)]+=1
for ((p,j,a,b),h),sup in supdata.items():
    for step,(da,db) in enumerate(((1,0),(0,1))):
        to=supdata.get(((p,j,a+da,b+db),h))
        if to is None: continue
        expected=tuple(max(A*x+B*y for x,y in (mv(H,(da,db)) for H in F)) for A,B in ns)
        slopes[step,(a,b)[step],tuple(v-u for u,v in zip(sup,to))==expected]+=1
print("N, tops, distinct chart states:",N,len(el),len({x[:2] for x in ch}))
print("endpoint-set statistics:",dict(hist))
print("first mismatches:",ex)
print("normal directions not among orbit normals:",{k:v for k,v in normals.items() if k not in ns})
print("chamber extra-point counts, distances from two tightest bounds:",dict(densex),dict(misspattern))
print("support slope transitions (axis, old parameter, agrees):",dict(sorted(slopes.items())))
```
