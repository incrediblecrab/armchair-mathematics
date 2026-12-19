```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
import ctypes
import random
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from sympy import Matrix, factorint

def scan_HS():
    # Resolve the order-8 collision by using the outer automorphism, not
    # by assuming that characters of the simple group agree on those classes.
    G = 44352000
    rng = random.Random(44352000)
    f = sum(1 << j for j in (0,1,5,6,7,9,11))
    code = [0]
    for j in range(12):
        c = f << j
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = {a for a in code if a.bit_count()==8}
    def bits(t): return [i for i in range(24) if t>>i&1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = min(a for a in octads if a>>22==3)
    inside,outside = bits(O),bits(((1<<24)-1)^O)
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycles):
        p = list(range(24))
        for cyc in cycles:
            for a,b in zip(cyc,cyc[1:]+cyc[:1]): p[a]=b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        assert all(mask(p[i] for i in bits(c)) in octads for c in octads)
        return np.array(p,dtype=np.uint8)
    seven = [i for i in inside if i!=23]
    six = [i for i in seven if i!=22]
    m23=[np.array([(j+1)%23 for j in range(23)]+[23],dtype=np.uint8),
         lift([seven[:3]]),lift([seven])]
    def orbit(gs,b,E):
        queue,tr=[b],{b:E}
        for y in queue:
            for g in gs:
                z=int(g[y])
                if z not in tr:
                    tr[z]=g[tr[y]]
                    queue.append(z)
        return queue,tr
    def stab(gs,b,E,num):
        pts,tr=orbit(gs,b,E)
        inv={y:np.argsort(t).astype(np.uint8) for y,t in tr.items()}
        out=[]
        for _ in range(15*num):
            y,g=rng.choice(pts),rng.choice(gs)
            s=inv[int(g[y])][g[tr[y]]]
            if np.any(s!=E): out.append(s)
            if len(out)==num: break
        return out
    m22=stab(m23,22,np.arange(24,dtype=np.uint8),7)
    bl=sorted(bits(q&((1<<22)-1)) for q in octads if q>>22==3)
    ix={tuple(v):i+23 for i,v in enumerate(bl)}
    def induce(p):
        return np.array([0,*[1+int(x) for x in p[:22]],
                         *[ix[tuple(sorted(p[v]))] for v in bl]],dtype=np.uint8)
    gs=list(map(induce,m22))
    outer=induce(lift([[22,23],six[:2]]))
    adj=np.zeros((100,100),dtype=np.uint8)
    adj[0,1:23]=1
    for j,v in enumerate(bl):
        adj[np.array(v)+1,j+23]=1
        for k in range(j):
            if not set(v).intersection(bl[k]): adj[k+23,j+23]=1
    adj=adj+adj.T
    assert np.all(adj.sum(axis=1)==22) and np.array_equal(adj,adj[outer[:,None],outer])
    E=np.arange(100,dtype=np.uint8)
    def iso(c,d):
        while True:
            colors=max(max(c),max(d))+1
            X=np.eye(colors,dtype=np.int16)
            _,lab=np.unique(np.vstack([np.column_stack([c,adj@X[c]]),
                                       np.column_stack([d,adj@X[d]])]),axis=0,return_inverse=True)
            c,d=lab[:100],lab[100:]
            freq=np.bincount(c,minlength=int(lab.max())+1)
            if not np.array_equal(freq,np.bincount(d,minlength=len(freq))): return
            if len(freq)==100:
                p=np.argsort(d)[c].astype(np.uint8)
                assert np.array_equal(adj,adj[p[:,None],p])
                return p
            if len(freq)==colors:break
        j=min((a for a,s in enumerate(freq) if s>1),key=lambda a:freq[a])
        i=np.flatnonzero(c==j)[0]
        c=c.copy()
        c[i]=len(freq)
        for k in np.flatnonzero(d==j):
            dd=d.copy()
            dd[k]=len(freq)
            p=iso(c,dd)
            if p is not None:return p
    c=np.zeros(100,dtype=int)
    d=c.copy()
    c[0]=d[1]=1
    aut=iso(c,d)
    assert aut is not None
    gs += [aut[g[np.argsort(aut)]] for g in gs[:3]]
    invgs=[np.argsort(g).astype(np.uint8) for g in gs]
    for attempt in range(8):
        size,gen,ts=G,gs,[]
        while size>1 and gen:
            b=int(np.flatnonzero(gen[0]!=E)[0])
            pts,tr=orbit(gen,b,E)
            assert size%len(pts)==0
            size//=len(pts)
            ts.append(np.array(list(tr.values())))
            if size>1:gen=stab(gen,b,E,22)
        if size==1:break
    else: raise ArithmeticError("HS chain incomplete")
    lengths=list(map(len,ts))
    cut=min(range(len(ts)+1),key=lambda j:max(prod(lengths[:j]),prod(lengths[j:])))
    def compose(ts):
        a=E[None,:]
        for t in ts:a=a[:,t].reshape(-1,len(E))
        return np.ascontiguousarray(a)
    A,B=compose(ts[:cut]),compose(ts[cut:])
    Ai,Bi=(np.argsort(t,axis=1).astype(np.uint8) for t in (A,B))
    if len(B)>len(A): A,Ai,B,Bi=Bi,B,Ai,A
    assert len(A)*len(B)==G
    def powers(a):
        pw=[E,a]
        while not np.array_equal(pw[-1],E):
            pw.append(a[pw[-1]])
            assert len(pw)<=65
        return pw
    src=r'''
#include <stdint.h>
#include <stddef.h>
static uint64_t mix(uint64_t z){
    z+=0x9e3779b97f4a7c15ULL;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);
}
void signatures(const uint8_t *X,int m,const uint8_t *g,const uint8_t *adj,uint64_t *ans){
    for(int row=0;row<m;row++){
        const uint8_t *x=X+100*(size_t)row;
        uint8_t p[100],cy[100],start[100],lens[100],seen[100]={0};
        int off=0,nb=0;uint64_t h=0;
        for(int i=0;i<100;i++)p[i]=x[g[i]];
        for(int i=0;i<100;i++)if(!seen[i]){
            int k=off,j=i;start[nb]=k;
            do{cy[off++]=j;seen[j]=1;j=p[j];}while(j!=i);
            lens[nb++]=off-k;
        }
        for(int i=0;i<nb;i++){
            int b=cy[start[i]],l=lens[i],inside=0;uint64_t neigh=0;
            for(int j=0;j<nb;j++){
                int m0=0;
                for(int s=start[j];s<start[j]+lens[j];s++)m0+=adj[b*100+cy[s]];
                neigh+=m0*mix(lens[j]);if(i==j)inside=m0;
            }
            h+=mix(neigh+mix(101*l+inside));
        }
        ans[row]=h;
    }
}'''
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/"hs_fusion.so")
        subprocess.run([shutil.which("cc"),"-x","c","-O3","-shared","-fPIC","-o",so,"-"],
                       input=src,text=True,check=True)
        fn=ctypes.CDLL(so).signatures
        fn.argtypes=[ctypes.c_void_p,ctypes.c_int]+[ctypes.c_void_p]*3
        fn.restype=None
        def hashes(X,g=E):
            X=np.ascontiguousarray(X,dtype=np.uint8).reshape(-1,100)
            out=np.empty(len(X),dtype=np.uint64)
            fn(X.ctypes.data,len(X),g.ctypes.data,adj.ctypes.data,out.ctypes.data)
            return out
        def key(p):return int(hashes(p)[0])
        oi=np.argsort(outer)
        pool={key(E):(1,1,G,E,1)}
        total=1
        p=E
        for it in range(1500):
            for _ in range(rng.randrange(4,14)):p=rng.choice(gs)[p]
            pw=powers(p)
            o=len(pw)-1
            for j in range(1,o):
                if o%j: continue
                a=pw[j]
                k=key(a)
                if k in pool:continue
                d=o//j
                units=[v for v in range(1,d) if gcd(v,d)==1]
                L=Counter(row.tobytes() for row in np.take_along_axis(B,a[Bi],axis=1))
                def cnt(q):
                    return sum(L.get(row.tobytes(),0) for row in np.take_along_axis(Ai,q[A],axis=1))
                cent=cnt(a)
                norm=sum(cnt(pw[j*v]) for v in units)
                assert cent and norm%cent==0 and G%norm==0
                t=1 if any(cnt(outer[pw[j*v][oi]]) for v in units) else 2
                assert all(key(pw[j*v])==k and key(outer[pw[j*v][oi]])==k for v in units)
                mass=t*G//norm*len(units)
                pool[k]=(d,mass,cent,a.copy(),t)
                total+=mass
                assert total<=G
            if total==G:break
        assert total==G
        ent=sorted(pool.items(),key=lambda z:(z[1][0],z[1][1],z[0]))
        names={k:j for j,(k,_) in enumerate(ent)}
        orders=[v[0] for _,v in ent]
        sizes=[v[1] for _,v in ent]
        ordinary=[G//v[2] for _,v in ent]
        reps=[v[3] for _,v in ent]
        split=[j for j,(_,v) in enumerate(ent) if v[4]==2]
        ncl=sum(c//s for c,s in zip(sizes,ordinary))
        assert len(split)==1
        h=split[0]
        assert orders[h]==8 and sizes[h]==5544000
        print("HS simple order",G,"outer-fused rational classes",len(ent),
              "ordinary classes",ncl,"unique split: two rational order-8 classes of",sizes[h]//2,flush=True)
        def all_conjugates(j):
            a=reps[j]
            pw=powers(a)
            d=orders[j]
            roots=[pw[v] for v in range(1,d) if gcd(v,d)==1]
            roots+= [outer[z[oi]] for z in roots]
            queue=list(dict.fromkeys(z.tobytes() for z in roots))
            seen=set(queue)
            for x in queue:
                b=np.frombuffer(x,dtype=np.uint8)
                for g,gi in zip(gs,invgs):
                    z=g[b[gi]].tobytes()
                    if z not in seen:
                        seen.add(z)
                        queue.append(z)
            assert len(queue)==sizes[j]
            return np.frombuffer(b''.join(queue),dtype=np.uint8).reshape(-1,100)
        r=len(reps)
        joint=Matrix.zeros(r)
        for i,j in enumerate(sorted(range(1,r),key=sizes.__getitem__)):
            if sizes[j]>300000:raise ArithmeticError("fused algebra still not separated")
            C=all_conjugates(j)
            M=[]
            for a in reps:
                ks,cs=np.unique(hashes(C,a),return_counts=True)
                row=[0]*r
                for k,s in zip(ks,cs):row[names[int(k)]]=int(s)
                M.append(row)
            assert all(sum(row)==sizes[j] for row in M)
            assert all(sizes[a]*M[a][b]==sizes[b]*M[b][a] for a in range(r) for b in range(r))
            joint+=(2*i+1)**2*Matrix(M)
            ev=joint.eigenvects()
            print("HS fused class sum",orders[j],sizes[j],"distinct eigenspaces",len(ev),"/",r,flush=True)
            if len(ev)==r:break
        assert len(ev)==r
        # The normalized eigenrow v is the average of u conjugate
        # ordinary irreducibles divided by their common degree d:
        # 1/<v,v> = u*d^2. Enumerate every integral possibility.
        options=[]
        for _,mult,vecs in ev:
            assert mult==1
            v=vecs[0]/vecs[0][0]
            m=Fraction(G,sum(int(s)*Fraction(x)**2 for s,x in zip(sizes,v)))
            assert m.denominator==1
            m=m.numerator
            opts=[]
            for u in range(1,ncl+1):
                d=isqrt(m//u)
                if u*d*d!=m:continue
                row=[Fraction(x)*u*d for x in v]
                if all(x.denominator==1 for x in row):
                    opts.append((d,u,list(map(int,row))))
            assert opts
            options.append(opts)
        lo=sum(min(x[1] for x in z) for z in options)
        options=[[x for x in z if lo-min(a[1] for a in z)+x[1]<=ncl] for z in options]
        packet_tables=[]
        for opt in product(*options):
            if sum(x[1] for x in opt)!=ncl:continue
            packets=sorted(opt)
            assert packets[0]==(1,1,[1]*r)
            # Exactly one pair of rational irreducible packets is exchanged
            # by outer: the equivalent permutation of rational class columns
            # fixes all but two columns. The two packet sums differ only on
            # those columns. Orthogonality in SIMPLE HS determines the gap.
            for j,(d,u,row) in enumerate(packets):
                if u%2:continue
                t=u//2
                s=sizes[h]//2
                gap=isqrt(t*G//s)
                if gap*gap*s!=t*G:continue
                x=row+[row[h]]
                x[h]+=gap
                x[-1]-=gap
                if any(a%2 for a in x):continue
                x=[a//2 for a in x]
                y=x.copy()
                y[h],y[-1]=y[-1],y[h]
                full=sorted([(a,b,z+[z[h]]) for i,(a,b,z) in enumerate(packets) if i!=j]
                            +[(d,t,x),(d,t,y)])
                packet_tables.append(full)
        assert packet_tables
        print("HS possible simple rational packet tables:",len(packet_tables),flush=True)
        sizes[h]//=2
        sizes.append(sizes[h])
        ordinary.append(ordinary[h])
        orders.append(orders[h])
        reps.append(outer[reps[h][oi]])
        assert sum(sizes)==G
        def mob(k):
            fac=factorint(k)
            return 0 if any(e>1 for e in fac.values()) else (-1)**len(fac)
        powerpar=[]
        phi=[]
        for i,a in enumerate(reps):
            o=orders[i]
            phi.append(sum(gcd(j,o)==1 for j in range(1,o+1)))
            pw=powers(a)
            ds=[j for j in range(1,o+1) if o%j==0]
            dest={1:i}
            for v in ds[1:]:
                dest[v]=names[key(pw[v])]
                assert dest[v]!=h
            for j in ds:powerpar.append((j,[(mob(j//v),dest[v]) for v in ds if j%v==0]))
        candidates=set()
        for packets in packet_tables:
            T=np.array([row for _,_,row in packets],dtype=np.int64)
            assert np.array_equal((T*np.array(sizes))@T.T,np.diag([G*t for d,t,row in packets]))
            rank=len(T)
            for lo in range(1,1<<(rank-1),8192):
                z=np.arange(lo,min(lo+8192,1<<(rank-1)),dtype=np.int64)
                flags=(z[:,None]>>np.arange(rank-1))&1
                ns=1+flags@T[1:,0]
                flags=flags[G%ns==0]
                V=1+flags@T[1:]
                good=np.all(V>=0,axis=1)
                for v in V[good].tolist():
                    n=v[0]
                    if any(c*y%n for c,y in zip(ordinary,v)):continue
                    if any(c*y%(n*k) for c,y,k in zip(sizes,v,phi)):continue
                    if any(y and (G//n)%o for y,o in zip(v,orders)):continue
                    if any((w:=sum(m*v[k] for m,k in terms))<0 or w%j for j,terms in powerpar):continue
                    D=sum(c for c,y in zip(sizes,v) if not y)
                    candidates.add((Fraction(D,G),n,D,tuple(v)))
        print("HS multiplicity-free coset-character superset:",len(candidates),"vectors, indices",
              sorted({z[1] for z in candidates}),flush=True)
        print("HS smallest candidates (delta,degree,D):",sorted({z[:3] for z in candidates})[:12],
              "strict violations",sum(z[0]<Fraction(89,325) for z in candidates),flush=True)
scan_HS()
```
