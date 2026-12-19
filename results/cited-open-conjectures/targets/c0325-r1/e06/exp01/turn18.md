```python
from itertools import combinations as C, permutations, product
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
import json, shutil, subprocess, time, zlib
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Direct owner/sign SAT audit for the 16 reconstructed pairs with parity
# leaves. Unlike the selector audit, these formulas do NOT assume a list of
# covers or any result of the parity DFS. Read only the skeleton columns.
h="""
78da95586d726c2b08dc903f1415752d53d9ff361e1f8d3a9999dc79954aeae464b0a18106f3783c1ed412d1f8498fc1a9b4f9234f8f9e4a4ef21c2f134dfdbdda1f0ba5998a7ca4a552d3b2c7aaaf72
2a251535482355fb2e89524e5d9e9bfc2c897fec880fa002522a7f40d5bf1980c092c236b8d10d93e5b79ad8510cb126f5c33c9003c47e1d733dead5be8ba55a54f9d2e7b7f6d5ec3b18987a08236ac5
561bb7d413ea6deffeafcff6e29ad8a9659767beec376b65296b55e293673da8a9f1570436cb1047f8eac98ce8158d2cea613e2877641198ef9769907099aa8bea743587c793e90a38b777febb5a377d
a1a81eb5d74895df4ba056e0bd37ed865a8c282fb830dd64ad254f533eddc4d541f69ee5449a5ada5d4ecc725a159eb27355494898cbf9ea51d11449b71260548e462a7fb7a457d0d7d46d424a9d34fb
6cd96d22afbc2eb3e5968dbcbeebab26c0f608b87a69163bdee086f59481aa9d32b2e2a3404396bde4cc0406c652434ad1bc335ce38836eb3b4b683392bd0e37b1d6b84da0341f740463e6cfad6bf158
18851168432afbcebff75eb3e2e9bffb8ed13713c64ef1320aa3edc98cbd8ca3e93a400d7f1ed5dac80ce406fde027648a5c44937aed2b723792d87e9219373b2c7b15e8c74fe48edcc0f5327787f578
01cbae5961dcd31d39c37a397c47563d4964ad33eeda7f9ba27fc8eb2d8fdd998e5e2b15301130a15ff959dbde5b2fa3b4985985bc3d19ff8ddc90da613417d463ff0eb91b2a4127c6b3714193aedbd6
41ed044f6a507d66c293f13d10a683ce1881c5ccc8caeaadf127e40615664bb0d70afd76fb1372c7088b61f4c6f82ab01018286b35e40677436ff89db1d7f16decc5dc0c3ff2fcc1f815996247d8b2de
ed98af9087a1963d7b8eb17744292ab294db912b928920af9a50b5389a60c68c77d9a06bca5513da86428a96cfbb2e8ad7e37d42f39440a9fc4c06bd417286f0501cf0ba26d07141cf6bc86b0db13267
2e17e284751496cff4246c289e1e7dca20ad3e1f0053dab9f2c76e9b56c30076aa3338a0d713686f3a7e82e56ca5867da3a3403352a64178ca58dba1be0cead8416507aad346d95983743d92bc4acb2d
f940cdfed98200e8a84a83346bcc19e323c742b1c7e37c2ad7d8411aa4ac23097c6d687ff96c73af90af6f7f3acc1771d5d571f954ce97fa96e4bb842aba7bdaae9903bb6995e1c1354c46fe8a62b6b5
c957a5b5747f4ac4c27913d4c9d74e0e1c541981dc8a9a20c89fef3cc53796bd81ef3b037651da2a5050e05b323bb25810e4c47a55084daf41668c44931de846bdb889e54a3b39efde75d982dd591fff
6267d968adbe1d77674717c8def7b25d4e36668a65761864a8400c989c745ec3c16065a6589e07f6a18afb085bdedd685efb71dcc980d4f70ca858b3f909c9952a439c8014ba3f30b49b65727cc74a99
b667efa5fba664eb62868e44b475df98ca46744da17d0b88dbe53a7ac698b0ce63db0593bf4da1f848ccbe27c992a417527921a30b43c273388fc3153efb32e0b71e476473badc8d98cfd6cfce6c8342
0e44e773bdc15971421d334f79d9f5aeeaf7f89fda9191c975df95947928bcdf1e7c5c74ef90794273e7fdceb5e79236ae478afb0d12c95ea251b27957695cc804f3abe8fed54cf9b8e6b8213986e95d
11777e8a31d8d3e66293b04c42cb8e8ab1a1583b7defaacf9d5f6523b5744ac791cb919d79b67ef7d92bc227ef00add73f50e29f2a0b92ef423ab05b756bc89fff0009dd9cce
"""
buf=bytes.fromhex(h);assert zlib.crc32(buf)==0xbbda14c4
inputs=[(R,B) for R,B,_ in json.loads(zlib.decompress(buf))]
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def mk(n,R):
    p,f=R
    p=sorted(p+[1<<x for x in range(n) if not any(m>>x&1 for m in p)])
    f=sorted(f+[1<<x|1<<y for x,y in C(range(n),2)
                if not any(m>>x&1 and m>>y&1 for m in p+f)])
    return tuple(p),tuple(f)
@lru_cache(None)
def options(n,P,F,cap):
    X=np.arange(1<<n); sz=np.array([i.bit_count() for i in range(1<<n)])
    g=lambda k:np.where(k>=2,3-k,0)
    k=[sz[X&m] for m in F]
    raw=sz+sum(g(z) for z in k)
    bound=[raw+h-3+sum(g(sz[X&m]+h) for m in P) for h in (0,1)]
    loss=[np.where(z>=2,z+1,0) for z in k];out=[]
    def visit(j,used,ls,z,rk):
        if ls and np.all(z[rk]<=bound[0][rk]) and np.all(z[1:]<=bound[1][1:]):
            out.append(ls)
        for t in range(j,len(F)):
            m=F[t]
            if not (used&m) and (used|m).bit_count()<=cap:
                visit(t+1,used|m,ls|(1<<t),z+loss[t],rk&((X&~m)!=0))
    visit(0,0,0,np.zeros_like(sz),sz>=2)
    return out
def aut(n,P,F):
    sig=[tuple(sorted((m in P,m.bit_count()) for m in P+F if m>>x&1)) for x in range(n)]
    G=[tuple(x for x in range(n) if sig[x]==q) for q in sorted(set(sig))]
    for perms in product(*(permutations(a) for a in G)):
        im=[0]*n
        for g,perm in zip(G,perms):
            for x,y in zip(g,perm):im[x]=y
        def image(m):return sum(1<<im[q] for q in bits(m))
        if im!=list(range(n)) and all(image(m) in P for m in P) and all(image(m) in F for m in F):
            yield im

def build(R,B):
    blocks=[tuple(range(8)),tuple(range(8,17))]
    S=[mk(8,R),mk(9,B)];F=[];grp=[];cls={};line={};offset=[]
    for c,(P,L) in enumerate(S):
        off=8*c;offset.append(len(F))
        for m in P:
            T=tuple(off+x for x in bits(m))
            for x in T:cls[x]=len(grp)
            grp.append(T)
        for m in L:
            T=tuple(off+x for x in bits(m))
            for i,j in C(T,2):line[i,j]=line[j,i]=len(F)
            F.append(T)
    pool=IDPool();one=pool.id('one');cnf=[[one]]
    def add(*ls):
        a=set(ls)
        if one in a or any(-i in a for i in a):return
        a.discard(-one);cnf.append(sorted(a))
    def amo(A):
        if len(A)<8:
            for x,y in C(A,2):add(-x,-y)
        else:cnf.extend(CardEnc.atmost(A,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def ex(A):add(*A);amo(A)
    O={};cells={(r,b):[] for r in blocks[0] for b in blocks[1]}
    for l,T in enumerate(F):
        A=[]
        for x in blocks[int(T[0]<8)]:
            v=O[l,x]=pool.id(('owner',l,x));A.append(v)
            for y in T:cells[min(x,y),max(x,y)].append(v)
        ex(A)
    for U in cells.values():amo(U)
    for c,pts in enumerate(blocks):
        n=8+c;b=17-n;P,L=S[1-c];off=offset[1-c]
        for x in pts:
            D=options(b,P,L,b-sum(x in T for T in F))
            A=[pool.id() for _ in D];ex(A)
            for j in range(len(L)):
                v=O[off+j,x]
                U=[s for s,p in zip(A,D) if p>>j&1]
                for s in U:add(-s,v)
                add(-v,*U)
    # Choose the lexicographically maximal owner-bit vector in its skeleton
    # automorphism orbit. No gauge for point heights is imposed concurrently.
    fi={T:l for l,T in enumerate(F)};keys=tuple(O)
    for c,(P,L) in enumerate(S):
        for perm in aut(8+c,P,L):
            im=list(range(17))
            for x,y in enumerate(perm):im[8*c+x]=8*c+y
            lm=[fi[tuple(sorted(im[x] for x in T))] for T in F]
            pref=one
            for l,x in keys:
                u,v=O[l,x],O[lm[l],im[x]]
                if u==v:continue
                add(-pref,u,-v)
                eq=pool.id()
                add(-pref,u,v,eq);add(-pref,-u,-v,eq)
                pref=eq
    def order(tag,i,j):
        return pool.id((tag,i,j)) if i<j else -pool.id((tag,j,i))
    def total(tag,K):
        for i,j,k in C(K,3):
            u,v,w=order(tag,i,j),order(tag,j,k),order(tag,i,k)
            add(-u,-v,w);add(u,v,-w)
    total('X',range(len(grp)))
    for T in grp:total('Y',T)
    # Changing the cut in the pencil through p makes this marked column first.
    first=max(range(len(grp)),key=lambda i:len(grp[i]))
    for k in range(len(grp)):
        if k!=first:add(order('X',first,k))
    @lru_cache(None)
    def xor(u,v):
        if u==one:return -v
        if v==one:return -u
        if u==v:return -one
        if u==-v:return one
        if u<0:return -xor(-u,v)
        if v<0:return -xor(u,-v)
        if u>v:return xor(v,u)
        w=pool.id()
        add(-u,-v,-w);add(u,v,-w);add(-u,v,w);add(u,-v,w)
        return w
    for q in range(17):
        X=[i for i in range(17) if cls[i]!=cls[q]]
        lab={i:line[q,i] if (i<8)==(q<8) else len(F)+i for i in X}
        K=sorted(set(lab.values()))
        def lt(a,b):return pool.id(('lt',q,a,b))
        for a,b in C(K,2):add(-lt(a,b),-lt(b,a))
        for a,b,c in permutations(K,3):add(lt(b,a),lt(c,b),-lt(c,a))
        for i,j in C(X,2):
            a,b=lab[i],lab[j]
            if a==b:continue
            u,v=lt(a,b),lt(b,a)
            if (i<8)==(j<8):
                z=-one if (i<8)==(q<8) or cls[i]==cls[j] else O[line[i,j],q]
            else:
                h,k=(i,j) if (i<8)==(q<8) else (j,i)
                z=O[line[q,h],k]
            add(-z,-u);add(-z,-v);add(z,u,v)
            side=order('X',cls[q],cls[i])
            if cls[i]==cls[j]:pos=-xor(side,order('Y',i,j))
            else:
                t=(q,i,j);ch=pool.id(('chi',*sorted(t)))
                if sum(x>y for x,y in C(t,2))%2:ch=-ch
                pos=xor(ch,xor(side,order('X',cls[q],cls[j])))
            add(-u,pos);add(-v,-pos)
    return pool.top,cnf

checker=r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Check{
 vector<vector<int>> C,W;vector<int> val,T;int head=0;bool bot=false;
 Check(int n):W(2*n+2),val(n+1){}
 int idx(int x){return abs(x)*2+(x<0);}
 int get(int x){return x>0?val[x]:-val[-x];}
 bool enq(int x){if(get(x))return get(x)>0;T.push_back(x);val[abs(x)]=x>0?1:-1;return true;}
 bool prop(){
  while(head<(int)T.size()){
   int f=-T[head++];auto&w=W[idx(f)];
   for(size_t j=0;j<w.size();){
    auto&c=C[w[j]];if(c[1]==f)swap(c[0],c[1]);if(c[0]!=f)abort();
    if(get(c[1])>0){j++;continue;}
    size_t k=2;while(k<c.size()&&get(c[k])<0)k++;
    if(k<c.size()){swap(c[0],c[k]);W[idx(c[0])].push_back(w[j]);w[j]=w.back();w.pop_back();}
    else if(!enq(c[1]))return false;else j++;
   }
  }return true;
 }
 void add(vector<int> const&c){
  if(bot)return;vector<int>d;for(int u:c){if(get(u)>0)return;if(!get(u))d.push_back(u);}
  if(d.empty()){bot=true;return;}if(d.size()==1){bot=!enq(d[0])||!prop();return;}
  int k=C.size();W[idx(d[0])].push_back(k);W[idx(d[1])].push_back(k);C.push_back(move(d));
 }
 bool rup(vector<int>const&c){
  if(bot)return true;int n=T.size();bool ok=true;
  for(int x:c)if(!enq(-x)){ok=false;break;}if(ok)ok=prop();
  while((int)T.size()>n){val[abs(T.back())]=0;T.pop_back();}head=n;return !ok;
 }
};
int main(int argc,char**argv){
 ifstream f(argv[1]),p(argv[2]);string s;int n,m;
 f>>s;if(s!="p")return 2;f>>s>>n>>m;if(s!="cnf")return 2;Check ck(n);
 for(int i=0;i<m;i++){vector<int>c;int x;while(f>>x&&x)c.push_back(x);if(!f)return 2;ck.add(c);}
 int rows=0;while(getline(p,s)){
  if(s.empty()||s[0]=='d')continue;istringstream in(s);vector<int>c;int x;
  while(in>>x&&x){if(abs(x)>n)return 3;c.push_back(x);}
  if(!in||!ck.rup(c))return 4;rows++;ck.add(c);if(c.empty()){cout<<rows<<endl;return 0;}
 }return 5;
}
'''
root=Path(mkdtemp(prefix="owner_direct_checked_",dir=".")).resolve()
(root/"checker.cpp").write_text(checker)
exe=root/"checker"
subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(root/"checker.cpp"),"-o",str(exe)],check=True)
manifest=[];pending=list(range(len(inputs)));t0=time.monotonic()
for seconds in (4,12,24):
    previous=pending;pending=[]
    for pos,k in enumerate(previous):
        if time.monotonic()-t0>235:
            pending.extend(previous[pos:]);break
        n,F=build(*inputs[k])
        cf=root/f"{k}.cnf";pf=root/f"{k}.drup"
        dim=(f"p cnf {n} {len(F)}\n"+"".join(" ".join(map(str,row))+" 0\n" for row in F)).encode()
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            timer=Timer(seconds,s.interrupt);timer.start()
            try:q=s.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            if q is None:
                pending.append(k);continue
            if q:raise RuntimeError(("unexpected sign model",k))
            proof=("\n".join(s.get_proof())+"\n").encode()
        cf.write_bytes(dim);pf.write_bytes(proof)
        try:
            cp=subprocess.run([str(exe),str(cf),str(pf)],text=True,capture_output=True,timeout=22)
        except subprocess.TimeoutExpired:
            pending.append(k);continue
        if cp.returncode:raise AssertionError(("independent verification",k,cp.returncode))
        count=int(cp.stdout)
        manifest.append([k,*inputs[k],n,len(F),count,sha256(dim).hexdigest(),sha256(proof).hexdigest()])
        for f,raw in ((cf,dim),(pf,proof)):
            f.with_suffix(f.suffix+".zlib").write_bytes(zlib.compress(raw,1));f.unlink()
        print("Direct all-owner CNF certified UNSAT",k,n,len(F),count,flush=True)
    print("seconds budget",seconds,"verified",len(manifest),"pending",pending,"time",round(time.monotonic()-t0,1),flush=True)
    if not pending or time.monotonic()-t0>235:break
raw=json.dumps(sorted(manifest),separators=(",",":")).encode()
(root/"manifest.json").write_bytes(raw)
print("Direct CNF/DRUP manifest",sha256(raw).hexdigest(),"checked additions",sum(z[5] for z in manifest))
for k in pending:print("Remaining direct encodings",k,inputs[k])
```
