```python
from itertools import combinations, permutations
from functools import reduce
from math import gcd
from time import monotonic
import sympy as sp

cases = [
("7-A",[16387,16396,16400,16416,16448,20352,28672,245,518,2057,266,1042,536,2082,4136,8258,1096,4226,4353,4672,5124,6160,8328,8464,8705,9248,10244,1025,260,288,544,320,2112]),
("7-B",[16387,16396,16432,16448,16768,17920,22528,24576,213,362,1030,521,4114,8216,2081,8228,10882,13569,772,1160,2320,3136,4256,4672,2052,4100,2056,4104,528,1040,544,1056,8256]),
("7-C",[16391,16408,16416,16448,20352,20480,24576,361,562,1108,2058,4108,145,2084,8258,12448,4354,4672,5121,6160,8464,8708,9224,10241,513,130,1026,132,260,136,520,1056,192,2112]),
("8-A",[32799,32864,33664,35840,45056,49152,289,546,16420,4136,1072,577,194,8260,16456,2128,21633,26882,6660,9736,1284,2184,4416,8352,16912,2049,8193,1026,4098,132,264,144,272,4112,8208,2080,1088]),
("8-B",[32799,32864,33664,35840,45056,49152,545,1058,16420,168,8240,2113,578,324,16456,4176,21633,26882,6660,9736,1296,2192,4384,8384,16912,257,8193,130,4098,132,1028,8196,264,2056,4104,2080,1088]),
("9-A",[65567,65568,65600,65920,67072,71680,90112,98304,32865,290,164,16424,8240,1090,580,4168,2128,43650,54532,769,1153,2312,3104,4240,4640,8512,9224,12289,16576,16912,18433,4098,16386,2052,8196,136,520,32776,272,1040,32784]),
("9-B",[65567,65568,65600,66432,68608,77824,81920,98304,225,2082,548,32808,1072,8258,324,16456,4176,54402,6664,9480,10372,18704,41488,1600,4384,16897,24608,33025,34880,1025,2049,4097,8193,258,514,1028,4100,16388,32772,136,144])
]

def bits(x):
    while x:
        k=x&-x
        yield k.bit_length()-1
        x-=k

def linemap(V,n):
    L={}
    for v in V:
        for i,j in combinations(bits(v),2):
            assert (i,j) not in L
            L[i,j]=L[j,i]=v
    assert len(L)==n*(n-1)
    return L

def pappus(V,n):
    L=linemap(V,n)
    for X,Y in combinations([v for v in V if v.bit_count()>=3],2):
        for a,b,c in combinations(bits(X&~Y),3):
            for d,e,f in permutations(bits(Y&~X),3):
                u=L[a,e]&L[b,d]; v=L[a,f]&L[c,d]; w=L[b,f]&L[c,e]
                if u and v and w and u!=v and not L[u.bit_length()-1,v.bit_length()-1]&w:
                    return False
    return True

def grid_survivors():
    G=[]
    for p in permutations(range(5)):
        for t in (0,1):
            ep=[2*p[i]+(j^t) for i in range(5) for j in (0,1)]
            gm={sum(1<<j for j in q):sum(1<<ep[j] for j in q)
                for k in (1,2) for q in combinations(range(10),k)}
            G.append((gm,p+(5+t,6-t)))
    def norm(a,b):return tuple(sorted(a))+tuple(sorted(b))
    seen=set(); reps=[]
    for I in combinations(range(5),3):
        for J in permutations(range(5),3):
            if any(i==j for i,j in zip(I,J)):continue
            grp=tuple((1<<(2*i))|(1<<(2*j+1)) for i,j in zip(I,J))
            singles=tuple(1<<(2*i+t) for i in range(5) for t in (0,1) if i not in (J if t else I))
            for thin in combinations(singles,2):
                k=norm(grp+tuple(x for x in singles if x not in thin),thin)
                if k not in seen:
                    reps.append(k)
                    seen.update(norm([g[x] for x in k[:5]],[g[x] for x in k[5:]]) for g,_ in G)
    E=[(1<<i)|(1<<(5+t)) for i in range(5) for t in (0,1)]
    survivors=[]
    for key in reps:
        wr=[next(j for j,k in enumerate(key) if k>>i&1) for i in range(10)]
        used=[sum(1<<j for e,j in zip(E,wr) if e>>i&1) for i in range(7)]
        autos=[]
        for g,lm in G:
            cols=tuple(g[x] for x in key)
            if norm(cols[:5],cols[5:])==key:
                bm=[key.index(x) for x in cols]
                autos.append((lm,[2*bm[i]+bm[5+t]-5 for i in range(5) for t in (0,1)]))
        wb=[-1]*10
        for i in (5,6):
            free=127^used[i]
            if free not in E or wb[E.index(free)]>=0:break
            wb[E.index(free)]=i;used[i]|=free
        else:
            orbit=set()
            def visit():
                if -1 not in wb:
                    if len(set(wb))!=7 or tuple(wb) in orbit:return
                    for lm,be in autos:
                        image=[-1]*10
                        for k,i in enumerate(wb):image[be[k]]=lm[i]
                        orbit.add(tuple(image))
                    V=[16384|31,16384|96,16384|(31<<7),16384|(96<<7)]
                    V.extend(e|(1<<(7+j)) for e,j in zip(E,wr))
                    V.extend((e<<7)|(1<<i) for e,i in zip(E,wb))
                    V.extend((1<<i)|(1<<(7+j)) for i in range(7) for j in range(7) if not used[i]>>j&1)
                    if pappus(V,15):survivors.append(V)
                    return
                opts,k=min((([i for i in range(5) if not used[i]&E[k]],k)
                            for k in range(10) if wb[k]<0),key=lambda q:len(q[0]))
                for i in opts:
                    wb[k]=i;used[i]^=E[k];visit();used[i]^=E[k];wb[k]=-1
            visit()
    return survivors

grids=grid_survivors()
assert len(grids)==2
cases.extend(zip(("7-D","7-E"),grids))

t=sp.symbols('t')
P=lambda x: sp.Poly(x,t,domain=sp.QQ)
O,I,T=map(P,(0,1,t))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def normalize(a):
    g=reduce(sp.Poly.gcd,a)
    if g.is_zero:return None
    a=tuple(x.exquo(g) for x in a)
    c=next(x.LC() for x in a if not x.is_zero)
    return tuple(x.mul_ground(1/c) for x in a)

def certificate(V):
    n=max(V).bit_length(); L=linemap(V,n)
    # A projective frame fixes four dual normals at e1,e2,e3,(1,1,1).
    # Complete it by joins and meets, allowing at most one free point
    # on an already determined line, written U+tV (the missing endpoint
    # is V itself, excluded by simplicity).
    flats=tuple(v for v in V if v.bit_count()>=3)
    @lru_cache(None)
    def closure(M):
        ops=[]
        while True:
            active=[(v,tuple(bits(v&M))[:2]) for v in flats if (v&M).bit_count()>=2 and v&~M]
            found=None
            for (v,ab),(w,cd) in combinations(active,2):
                u=v&w&~M
                if u:
                    found=(u.bit_length()-1,*ab,*cd)
                    break
            if found is None:return M,tuple(ops)
            ops.append(found);M|=1<<found[0]
    jobs=[]
    for frame in combinations(range(n),4):
        M=sum(1<<i for i in frame)
        if any((M&v).bit_count()>=3 for v in flats):continue
        S,ops=closure(M)
        def queue(Q,moves,free):
            if not moves:return
            # Redundant required incidences make the strongest jobs first.
            excess=sum(max(0,(v&Q).bit_count()-2) for v in flats)-2*(Q.bit_count()-4)+free
            jobs.append((free,-excess,-Q.bit_count(),frame,moves))
        queue(S,ops,0)
        for k in range(n):
            if S>>k&1:continue
            v=next((v for v in flats if v>>k&1 and (v&S).bit_count()>=2),None)
            if v is not None:
                ab=tuple(bits(v&S))[:2]
                Q,tail=closure(S|1<<k)
                queue(Q,ops+((k,*ab),)+tail,1)
    jobs.sort()
    # Limit only this independent algebraic cross-check, not the preceding census.
    for free in (0,1):
        pool=[j for j in jobs if j[0]==free]
        for _,ex,size,frame,ops in pool[:60]:
            xy=dict(zip(frame,((I,O,O),(O,I,O),(O,O,I),(I,I,I))))
            eq=O; inequ=[]; reasons=[]
            for l,op in enumerate(ops):
                k,a,b,*cd=op
                vec=(cross(cross(xy[a],xy[b]),cross(xy[cd[0]],xy[cd[1]])) if cd
                     else tuple(x+T*y for x,y in zip(xy[a],xy[b])))
                vec=normalize(vec)
                if vec is None:
                    return frame,ops[:l+1],("forced zero point",k)
                for u,v in combinations(xy,2):
                    det=sum((x*y for x,y in zip(cross(xy[u],xy[v]),vec)),O)
                    if L[u,v]>>k&1:
                        if not det.is_zero:
                            old=eq
                            eq=eq.gcd(det).monic()
                            if eq!=old:reasons.append(((u,v,k),str(det.monic().as_expr())))
                    elif det.is_zero:
                        return frame,ops[:l+1],("forced extra collinearity",(u,v,k))
                    else:inequ.append(det)
                if not eq.is_zero:
                    allow=eq.sqf_part()
                    for g in inequ:
                        if allow.degree()<=0:break
                        allow=allow.exquo(allow.gcd(g))
                    if allow.degree()==0 or allow.count_roots(-sp.oo,sp.oo)==0:
                        return frame,ops[:l+1],("required determinants",reasons,
                            "gcd",str(eq.as_expr()),"after nonzero determinants",str(allow.monic().as_expr()))
                xy[k]=vec
    return None

from functools import lru_cache
start=monotonic()
for name,V in cases:
    c=certificate(V)
    print(name,"frame, constructions, obstruction:",c,flush=True)
    if name in ("7-D","7-E"):print("grid flat masks",V,flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
