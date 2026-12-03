```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
import random
import numpy as np
from sympy import Matrix, factorint

# Identify the degree-22275 McL candidate independently of the character
# sieve. There is a unique involution class, so g fixes some involution
# under conjugation exactly when C_G(g) has even order.
G = 898128000
mc = [(1,1,1),(2,22275,1),(3,30800,1),(3,924000,1),(4,9355500,1),
      (5,1197504,1),(5,35925120,1),(6,2494800,1),(6,24948000,1),
      (7,128304000,2),(8,112266000,1),(9,66528000,2),(10,29937600,1),
      (11,163296000,2),(12,74844000,1),(14,128304000,2),
      (15,59875200,2),(30,59875200,2)]
assert sum(s for o,s,k in mc)==G
zeros=[(o,s//k,G//(s//k)) for o,s,k in mc if (G//(s//k))%2 for _ in range(k)]
D=sum(s for o,s,c in zeros)
print("McL/C_McL(2A), index 22275: zero ordinary classes (order,size,centralizer)",
      zeros,"D",D,"delta",Fraction(D,G),"gap",325*D-89*G,flush=True)

def hs_scan():
    # Build simple HS on the 100-vertex Higman-Sims graph, then reconstruct
    # its whole rational character algebra rather than guessing subgroups.
    rng=random.Random(44352000)
    G=44352000
    f=sum(1<<j for j in (0,1,5,6,7,9,11))
    code=[0]
    for j in range(12):
        c=f<<j
        c|=(c.bit_count()%2)<<23
        code += [a^c for a in code]
    octads={c for c in code if c.bit_count()==8}
    def bits(t): return [i for i in range(24) if t>>i&1]
    def mask(s): return sum(1<<int(i) for i in s)
    O=min(o for o in octads if o>>22==3)
    inside,outside=bits(O),bits(O^((1<<24)-1))
    meet=[q for q in octads if (q&O).bit_count()==4]
    def sig(r,s): return frozenset(q&O for q in meet if q>>r&1 and q>>s&1)
    def lift(cycle):
        p=list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a]=b
        by={sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        assert all(mask(p[i] for i in bits(q)) in octads for q in octads)
        return np.array(p,dtype=np.uint8)
    seven=[i for i in inside if i!=23]
    m23=[np.array([(j+1)%23 for j in range(23)]+[23],dtype=np.uint8),
         lift(seven[:3]),lift(seven)]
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
    assert len(bl)==77
    ix={tuple(v):i+23 for i,v in enumerate(bl)}
    def induce(p):
        return np.array([0,*[1+int(x) for x in p[:22]],
                         *[ix[tuple(sorted(p[v]))] for v in bl]],dtype=np.uint8)
    gs=list(map(induce,m22))
    adj=np.zeros((100,100),dtype=np.uint8)
    adj[0,1:23]=1
    for j,v in enumerate(bl):
        adj[np.array(v)+1,j+23]=1
        for k in range(j):
            if not set(v).intersection(bl[k]): adj[k+23,j+23]=1
    adj=adj+adj.T
    assert np.all(adj.sum(axis=1)==22)
    E=np.arange(100,dtype=np.uint8)
    def iso(c,d):
        # Simultaneous equitable refinement followed by individualization.
        while True:
            colors=max(max(c),max(d))+1
            X=np.eye(colors,dtype=np.int16)
            a=np.column_stack([c,adj@X[c]])
            b=np.column_stack([d,adj@X[d]])
            _,lab=np.unique(np.vstack([a,b]),axis=0,return_inverse=True)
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
    # Use a conjugate of M22, not the graph automorphism itself, to stay
    # in the simple group even if the isomorphism found is outer.
    gs += [aut[g[np.argsort(aut)]] for g in gs[:3]]
    def chain():
        for _ in range(8):
            size,gen,ts=G,gs,[]
            while size>1 and gen:
                b=int(np.flatnonzero(gen[0]!=E)[0])
                pts,tr=orbit(gen,b,E)
                assert size%len(pts)==0
                size//=len(pts)
                ts.append(np.array(list(tr.values())))
                if size>1:gen=stab(gen,b,E,22)
            if size==1:return ts
        raise ArithmeticError("HS chain incomplete")
    ts=chain()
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
    print("HS certified chain",lengths,flush=True)
    def powers(a):
        pw=[E,a]
        while not np.array_equal(pw[-1],E):
            pw.append(a[pw[-1]])
            assert len(pw)<=65
        return pw
    codes=rng.sample(range(1,2**61),101)
    def signature(p):
        unseen=set(range(100))
        blocks=[]
        while unseen:
            a=min(unseen)
            b=[]
            while a in unseen:
                unseen.remove(a)
                b.append(a)
                a=int(p[a])
            blocks.append(b)
        lengths=np.empty(100,dtype=int)
        for b in blocks:lengths[b]=len(b)
        L=sorted(set(lengths))
        nc=np.stack([adj[:,lengths==l].sum(axis=1) for l in L],axis=1)
        return tuple(sorted((len(b),int(adj[b[0],b].sum()),tuple(map(int,nc[b[0]]))) for b in blocks))
    invgs=[np.argsort(g).astype(np.uint8) for g in gs]
    pool={signature(E):[(1,1,G,E)]}
    total=1
    p=E
    for it in range(700):
        for _ in range(rng.randrange(4,14)):p=rng.choice(gs)[p]
        pw=powers(p)
        o=len(pw)-1
        for j in range(1,o):
            if o%j:continue
            a=pw[j]
            k=signature(a)
            if k in pool and it<170:continue
            d=o//j
            units=[v for v in range(1,d) if gcd(v,d)==1]
            L=Counter(row.tobytes() for row in np.take_along_axis(B,a[Bi],axis=1))
            def cnt(q):
                return sum(L.get(row.tobytes(),0) for row in np.take_along_axis(Ai,q[A],axis=1))
            if k in pool and any(any(cnt(powers(t)[v]) for v in units) for _,_,_,t in pool[k]):
                continue
            cent=cnt(a)
            norm=cent+sum(cnt(pw[j*v]) for v in units[1:])
            assert cent and norm%cent==0 and G%norm==0
            c=G//norm*len(units)
            pool.setdefault(k,[]).append((d,c,cent,a.copy()))
            total+=c
            assert total<=G
        if total==G:break
    print("HS rational inventory",total,"of",G,"signature collisions",
          [(rows[0][0],len(rows)) for rows in pool.values() if len(rows)>1],flush=True)
    assert total==G
    entries=sorted([(o,c,cent,p,k) for k,rows in pool.items() for o,c,cent,p in rows],
                   key=lambda z:(z[0],z[1],z[2]))
    orders=[v[0] for v in entries]
    sizes=[v[1] for v in entries]
    ordinary=[G//v[2] for v in entries]
    reps=[v[3] for v in entries]
    ncl=sum(c//s for c,s in zip(sizes,ordinary))
    print("HS rational classes (order,size,ordinary class count)",
          list(zip(orders,sizes,[c//s for c,s in zip(sizes,ordinary)])),flush=True)
    # First use the exact distribution of centralizers as an independent
    # screen: elements with odd centralizer fix no involution of EITHER class.
    odd=sum(s for s,z in zip(sizes,entries) if z[2]%2)
    print("HS involution centralizer actions: common lower bound",Fraction(odd,G),flush=True)

    from pathlib import Path
    from tempfile import TemporaryDirectory
    import ctypes,shutil,subprocess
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
            int b=cy[start[i]],l=lens[i],inside=0;
            uint64_t neigh=0;
            for(int j=0;j<nb;j++){
                int m0=0;
                for(int s=start[j];s<start[j]+lens[j];s++)m0+=adj[b*100+cy[s]];
                neigh+=m0*mix(lens[j]);
                if(i==j)inside=m0;
            }
            h+=mix(neigh+mix(101*l+inside));
        }
        ans[row]=h;
    }
}'''
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/"hs_classes.so")
        subprocess.run([shutil.which("cc"),"-x","c","-O3","-shared","-fPIC","-o",so,"-"],
                       input=src,text=True,check=True)
        fn=ctypes.CDLL(so).signatures
        fn.argtypes=[ctypes.c_void_p,ctypes.c_int]+[ctypes.c_void_p]*3
        def hashes(X,g=E):
            X=np.ascontiguousarray(X,dtype=np.uint8).reshape(-1,100)
            out=np.empty(len(X),dtype=np.uint64)
            fn(X.ctypes.data,len(X),g.ctypes.data,adj.ctypes.data,out.ctypes.data)
            return out
        hkeys=list(map(int,hashes(reps)))
        if len(set(hkeys))<len(reps):
            print("HS algebra needs an additional class invariant; not treating fused columns as distinct",flush=True)
            return
        names={k:i for i,k in enumerate(hkeys)}
        def all_conjugates(j):
            a=reps[j]
            pw=powers(a)
            d=orders[j]
            queue=list(dict.fromkeys(pw[v].tobytes() for v in range(1,d) if gcd(v,d)==1))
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
            if sizes[j]>300000:
                print("HS character algebra not separated within class-size limit",flush=True)
                return
            C=all_conjugates(j)
            M=[]
            for a in reps:
                ks,cs=np.unique(hashes(C,a),return_counts=True)
                row=[0]*r
                for h,c in zip(ks,cs):row[names[int(h)]]=int(c)
                M.append(row)
            assert all(sum(row)==sizes[j] for row in M)
            assert all(sizes[a]*M[a][b]==sizes[b]*M[b][a] for a in range(r) for b in range(r))
            joint+=(2*i+1)**2*Matrix(M)
            ev=joint.eigenvects()
            print("HS class-sum diagonalization",orders[j],sizes[j],len(ev),"/",r,flush=True)
            if len(ev)==r:break
        else:raise ArithmeticError("HS characters not separated")
        packets=[]
        for _,mult,vecs in ev:
            assert mult==1
            v=vecs[0]/vecs[0][0]
            m=Fraction(G,sum(int(s)*Fraction(x)**2 for s,x in zip(sizes,v)))
            assert m.denominator==1
            m=m.numerator
            t=prod(int(p) for p,e0 in factorint(m).items() if e0%2)
            d=isqrt(m//t)
            assert t*d*d==m
            row=[Fraction(x)*t*d for x in v]
            assert all(x.denominator==1 for x in row)
            packets.append((d,t,list(map(int,row))))
        packets.sort()
        tot=sum(t for d,t,row in packets)
        print("HS packet sizes sum",tot,"ordinary classes",ncl,flush=True)
        assert tot==ncl and packets[0][:2]==(1,1)
        T=np.array([row for _,_,row in packets],dtype=np.int64)
        assert np.array_equal((T*np.array(sizes))@T.T,np.diag([G*t for _,t,_ in packets]))
        def mobius(k):
            fac=factorint(k)
            return 0 if any(e>1 for e in fac.values()) else (-1)**len(fac)
        powerpar=[]
        phi=[]
        for i,a in enumerate(reps):
            o=orders[i]
            phi.append(sum(gcd(j,o)==1 for j in range(1,o+1)))
            pw=powers(a)
            ds=[j for j in range(1,o+1) if o%j==0]
            for j in ds:
                powerpar.append((j,[(mobius(j//v),names[int(hashes(pw[v])[0])]) for v in ds if j%v==0]))
        candidates=[]
        for lo in range(1,1<<(r-1),4096):
            z=np.arange(lo,min(lo+4096,1<<(r-1)),dtype=np.int64)
            flags=(z[:,None]>>np.arange(r-1))&1
            V=1+flags@T[1:]
            good=(G%V[:,0]==0)&np.all(V>=0,axis=1)
            for vals,flags0 in zip(V[good].tolist(),flags[good].tolist()):
                n=vals[0]
                if any(c*y%n for c,y in zip(ordinary,vals)):continue
                if any(c*y%(n*k) for c,y,k in zip(sizes,vals,phi)):continue
                if any(y and (G//n)%o for y,o in zip(vals,orders)):continue
                if any((v:=sum(m*vals[k] for m,k in terms))<0 or v%j for j,terms in powerpar):continue
                D=sum(s for s,y in zip(sizes,vals) if not y)
                candidates.append((Fraction(D,G),n,D,[d for (d,t,_),f in zip(packets[1:],flags0) if f]))
        print("HS rational multiplicity-free coset candidates",len(candidates),"indices",
              sorted({z[1] for z in candidates}),"smallest",sorted(candidates)[:8],
              "strict violations",sum(z[0]<Fraction(89,325) for z in candidates),flush=True)
hs_scan()
```
