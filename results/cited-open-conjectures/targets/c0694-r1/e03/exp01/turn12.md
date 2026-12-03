```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from pathlib import Path
from math import lcm
import ctypes, shutil, subprocess, tempfile
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

# Resolve the global NONNEGATIVITY question in the (4,2) branch. First
# try smaller anchor groups, then enlarge only if necessary. Seek a
# strictly positive margin at every orbit not forced to zero or one.
I = bytes(range(16))
C = bytes([1,2,3,0,5,4,*range(6,16)])
T = tuple(combinations(range(16),2))
pr = (0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)

@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((j,)+q for j in range(min(n,cap),0,-1)
                 for q in parts(n-j,j))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<z<a for z in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

def parity(g):
    return sum(a>b for i,a in enumerate(g) for b in g[i+1:])%2

P=parts(16)
ps=[[q for q in P if (16-len(q))%2==s] for s in (0,1)]
char=[{},{}]
for p in P:
    b=tuple((p[i] if i<len(p) else 0)+15-i for i in range(16))
    if chi(b,(2,)+(1,)*14):
        continue
    for s in (0,1):
        v=tuple(chi(b,q) for q in ps[s])
        if any(v) and tuple(-t for t in v) not in char[s]:
            char[s].setdefault(v,p)
tab=np.zeros((65537,7),dtype=np.int32)
for s in (0,1):
    for i,q in enumerate(ps[s]):
        code=int(np.prod([pr[h] for h in q],dtype=np.int64))
        tab[code,:len(char[s])]=[v[i] for v in char[s]]

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
using namespace std;
using P=array<int,6>;
P sig,gaps,rot[8],inv[8]; uint8_t*gout;int*flags;int num=0;
int eq[8],ne,psign,goal;
int c[16]={1,2,3,0,5,4,6,7,8,9,10,11,12,13,14,15};
void tail(uint8_t*g,int free,int cap,int par){
 if(free==16){
  if(par)return;
  copy(g,g+16,gout+16*num);int a=0,b=0;
  for(int i=0;i<16;i++){a+=g[i]!=i;b+=g[i]!=c[i];}
  flags[num++]=(a==0||b==0)?1:(min(a,b)<5?-1:0);return;
 }
 for(int d=1;d<=min(16-free,cap);d++){
  for(int i=0;i<d;i++)g[free+i]=free+(i+1)%d;
  tail(g,free+d,d,par^((d-1)&1));
 }
}
void gapsgen(int i,int rem){
 if(i<6){
  for(int d=0;d<=rem;d++){gaps[i]=d;gapsgen(i+1,rem-d);}
  return;
 }
 for(int j=0;j<ne;j++){
  P t;for(int z=0;z<6;z++)t[z]=gaps[inv[eq[j]][z]];
  if(t<gaps)return;
 }
 uint8_t g[16];int free=6;
 for(int z=0;z<6;z++){
  int a=z;for(int l=0;l<gaps[z];l++){g[a]=free;a=free++;}
  g[a]=sig[z];
 }
 tail(g,free,16,psign^((10-rem)&1));
}
extern "C" int generate(uint8_t*out,int*fl){
 gout=out;flags=fl;num=0;
 for(int i=0;i<8;i++){
  for(int z=0;z<6;z++){
   int a=z<4?(z+i/2)%4:4+(z-4+i%2)%2;
   rot[i][z]=a;inv[i][a]=z;
  }
 }
 iota(sig.begin(),sig.end(),0);
 do{
  bool ok=true;ne=0;
  for(int i=0;i<8;i++){
   P t;for(int z=0;z<6;z++)t[rot[i][z]]=rot[i][sig[z]];
   if(t<sig){ok=false;break;}if(t==sig)eq[ne++]=i;
  }
  if(!ok)continue;psign=0;
  for(int i=0;i<6;i++)for(int j=0;j<i;j++)psign^=sig[j]>sig[i];
  gapsgen(0,10);
 }while(next_permutation(sig.begin(),sig.end()));
 return num;
}
extern "C" void fill(const uint8_t*g,int ng,const uint8_t*h,int nh,
 const int* offsets,const int* dims,const int*tab,int*mat,int width){
 const int prime[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
 for(int i=0;i<ng;i++,g+=16,mat+=width){
  for(int j=0;j<nh;j++){
   const uint8_t*u=h+16*j;
   unsigned left=65535;int code=1;
   while(left){
    int a=__builtin_ctz(left),b=a,l=0;
    do{left^=1u<<b;b=u[g[b]];l++;}while(a!=b);
    code*=prime[l];
   }
   int*out=mat+offsets[j];const int*x=tab+7*code;
   for(int t=0;t<dims[j];t++)out[t]+=x[t];
  }
 }
}
'''
rots=[tuple([(i+a)%4 for i in range(4)]+[4+b,5-b])
      for a in range(4) for b in range(2)]
def inverse(h):
    return tuple(sorted(range(len(h)),key=h.__getitem__))
def orbit(h):
    inv=inverse(h)
    ch=tuple(C[inv[i]] for i in range(6))
    return sorted({tuple(r[u[j]] for j in inverse(r))
                   for u in (h,ch) for r in rots})
orbs=[orbit(h) for h in permutations(range(6)) if orbit(h)[0]==h]

def run(lib,d):
    ptr=ctypes.c_void_p
    lib.generate.argtypes=[ptr,ptr]
    lib.fill.argtypes=[ptr,ctypes.c_int,ctypes.c_char_p,ctypes.c_int,
                       ptr,ptr,ptr,ptr,ctypes.c_int]
    n=778870
    gs=np.empty((n,16),dtype=np.uint8)
    flag=np.empty(n,dtype=np.int32)
    assert lib.generate(gs.ctypes.data,flag.ctypes.data)==n
    local=np.flatnonzero(flag)
    ordinary=np.flatnonzero(flag==0)
    assert (len(local),sum(flag==1))==(88,2)
    b=np.where(flag[local]==1,119,-1)

    for name,pred in [
        ("rotations",lambda u:u in rots),
        ("preserve 4+2",lambda u:all(u[i]<4 for i in range(4))),
        ("all marked anchors",lambda u:True)]:
        hs=[];offs=[];dims=[];width=0
        for orb in orbs:
            if not pred(orb[0]):
                continue
            assert all(pred(u) for u in orb)
            dim=len(char[parity(orb[0])])
            for u in orb:
                hs.append(bytes(inverse(u))+I[6:])
                offs.append(width);dims.append(dim)
            width+=dim
        H=b''.join(hs)
        offs=np.array(offs,dtype=np.int32)
        dims=np.array(dims,dtype=np.int32)
        def fill(g,out):
            g=np.ascontiguousarray(g)
            out.fill(0)
            lib.fill(g.ctypes.data,len(g),H,len(hs),offs.ctypes.data,
                     dims.ctypes.data,tab.ctypes.data,out.ctypes.data,width)
        L=np.empty((len(local),width),dtype=np.int32)
        fill(gs[local],L)
        SL=sp.Matrix(L.tolist())
        rr=SL.T.rref()[1]
        if SL.row_join(sp.Matrix(b.tolist())).rank()!=len(rr):
            print(name,"cannot interpolate pins and exclusions even over Q, rank",
                  len(rr),"columns",width,flush=True)
            continue
        ii=np.array(rr,dtype=int)
        E=L[ii,:]
        target=b[ii]
        print(name,"anchor permutations",len(hs),"features",width,
              "independent local equalities",len(ii),flush=True)
        M=np.memmap(d/f"features-{width}.bin",dtype=np.int32,mode="w+",
                    shape=(n,width))
        for lo in range(0,n,8192):
            fill(gs[lo:lo+8192],M[lo:lo+8192])
        assert np.array_equal(M[local],L)
        # Feasibility at fixed margin, minimizing scaled coefficient L1.
        # Start with shell-like rows and add violated inequalities.
        use=np.array([],dtype=int)
        scale=np.maximum(1,np.asarray(np.max(np.abs(L),axis=0),dtype=float))
        sign=np.r_[np.ones(width),np.ones(width)]
        E0=E/scale
        E0=np.hstack((E0,-E0))
        rng=np.random.default_rng(42)
        use=rng.choice(ordinary,min(1000,len(ordinary)),replace=False)
        success=False
        for margin in (0.03,0.0001,0.):
            for it in range(80):
                A=M[use]/scale
                AA=np.hstack((A,-A))
                G=np.vstack((-AA,AA))
                rhs=np.repeat([1.-margin,119.-margin],len(use))
                res=linprog(sign,A_ub=G,b_ub=rhs,A_eq=E0,b_eq=target,
                            bounds=(0,None),method="highs-ds")
                if not res.success:
                    print(" margin",margin,"LP search status",res.message,flush=True)
                    break
                v=(res.x[:width]-res.x[width:])/scale
                values=np.empty(n)
                for lo in range(0,n,4096):
                    values[lo:lo+4096]=np.einsum("ij,j->i",M[lo:lo+4096],v)
                vo=values[ordinary]
                viol=np.maximum(-1+margin-vo,vo-119+margin)
                if max(viol)<=1e-7:
                    # Recover the exact local equalities by rational projection.
                    # Enough slack avoids dependence on a floating boundary.
                    nz=np.flatnonzero(abs(v)>1e-13)
                    Q=sp.Matrix(E[:,nz].tolist())
                    rows=Q.T.rref()[1]
                    Q=Q[list(rows),:]
                    js=Q.rref()[1]
                    fr=[j for j in range(len(nz)) if j not in js]
                    w=[sp.Rational(round(v[j]*10**12),10**12) for j in nz]
                    rhsq=sp.Matrix([int(target[j]) for j in rows])
                    for j in fr:
                        rhsq-=Q[:,j]*w[j]
                    sol=Q[:,list(js)].inv()*rhsq
                    for j,x in zip(js,sol):
                        w[j]=x
                    den=lcm(*(int(x.q) for x in w))
                    z=[int(x*den) for x in w]
                    assert sp.Matrix(L[:,nz].tolist())*sp.Matrix(z)==den*sp.Matrix(b.tolist())
                    mn=None;mx=None
                    for lo in range(0,len(ordinary),4096):
                        mask=ordinary[lo:lo+4096]
                        y=M[mask[:,None],nz].astype(object)@np.array(z,dtype=object)
                        a,h=min(y),max(y)
                        mn=a if mn is None else min(mn,a)
                        mx=h if mx is None else max(mx,h)
                    low=sp.Rational(den+mn,120*den)
                    high=sp.Rational(den+mx,120*den)
                    print(" exact unforced density extrema",low,high,flush=True)
                    if 0<=low<=high<=1:
                        print("FULL bounded rational count witness for branch (4,2);",
                              "nonzero coefficients",len(nz),"denominator",den,
                              "indices/numerators",list(zip(nz.tolist(),z)),flush=True)
                        success=True
                    break
                bad=np.flatnonzero(viol>1e-7)
                order=np.argsort(viol[bad])
                ids=np.r_[bad[order[-min(55,len(bad)):]],
                          rng.choice(bad,min(35,len(bad)),replace=False)]
                use=np.unique(np.r_[use,ordinary[ids]])
            if success:
                return
        del M
        (d/f"features-{width}.bin").unlink()

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    run(lib,d)
```
