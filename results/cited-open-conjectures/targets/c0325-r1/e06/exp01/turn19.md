```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
import json, shutil, subprocess, time, zlib
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Four outstanding direct proofs. Share a side variable for each finite
# secant L and point q off L: [i,j,q]=sgn(x_j-x_i)*side(L,q) for EVERY
# pair on L, including pairs involving its selected owner. This propagates
# collinearity before a complete cover is selected.
r0=([24,227],[76,148]); r1=([227],[44,84,152])
bl=[76,148,280,483]
cases={0:(r0,([5,10,48],bl)),1:(r0,([5,80,136],bl)),
       4:(r1,([5,10,80],bl)),5:(r1,([5,80,136],bl))}
def bits(m):return tuple(i for i in range(m.bit_length()) if m>>i&1)
def sk(n,C0):
    p,f=C0
    p=tuple(sorted(p+[1<<x for x in range(n) if not any(t>>x&1 for t in p)]))
    f=tuple(sorted(f+[1<<x|1<<y for x,y in C(range(n),2)
                      if not any(m>>x&1 and m>>y&1 for m in (*p,*f))]))
    return p,f

@lru_cache(None)
def options(n,p,f,capacity):
    X=np.arange(1<<n); w=np.array([i.bit_count() for i in range(1<<n)])
    g=lambda k:np.where(k>=2,3-k,0)
    k=[w[X&m] for m in f];raw=w+sum(g(z) for z in k)
    lim=[raw+h-3+sum(g(w[X&m]+h) for m in p) for h in (0,1)]
    loss=[np.where(z>=2,z+1,0) for z in k];out=[]
    def visit(z,occupied,ls,cost,rk):
        if ls and np.all(cost[rk]<=lim[0][rk]) and np.all(cost[1:]<=lim[1][1:]):
            out.append(ls)
        for j in range(z,len(f)):
            m=f[j]
            if not occupied&m and (occupied|m).bit_count()<=capacity:
                visit(j+1,occupied|m,ls|1<<j,cost+loss[j],rk&((X&~m)!=0))
    visit(0,0,0,np.zeros_like(w),w>=2)
    return out

def automorphisms(n,p,f):
    sig=[tuple(sorted((m in p,m.bit_count()) for m in p+f if m>>x&1)) for x in range(n)]
    G=[tuple(x for x in range(n) if sig[x]==s) for s in sorted(set(sig))]
    for perms in product(*(permutations(T) for T in G)):
        a=list(range(n))
        for T,V in zip(G,perms):
            for x,y in zip(T,V):a[x]=y
        def image(m):return sum(1<<a[x] for x in bits(m))
        if a!=list(range(n)) and all(image(m) in p for m in p) and all(image(m) in f for m in f):
            yield a

def build(R,B):
    E=range(17); color=lambda i:int(i>=8)
    blocks=[tuple(range(8)),tuple(range(8,17))]
    S=[sk(8,R),sk(9,B)];T=[];cls={};G=[];line={};offset=[]
    for c,(p,f) in enumerate(S):
        off=8*c;offset.append(len(T))
        for m in p:
            a=tuple(off+x for x in bits(m))
            for x in a:cls[x]=len(G)
            G.append(a)
        for m in f:
            a=tuple(off+x for x in bits(m))
            for x,y in C(a,2):line[x,y]=line[y,x]=len(T)
            T.append(a)
    pool=IDPool();one=pool.id('one');F={(one,)}
    def add(*c):
        s=set(c)
        if one in s or any(-i in s for i in s):return
        s.discard(-one);F.add(tuple(sorted(s)))
    def eq(a,b,*guards):
        add(*[-g for g in guards],-a,b);add(*[-g for g in guards],a,-b)
    def amo(A):
        if len(A)<10:
            for a,b in C(A,2):add(-a,-b)
        else:
            for row in CardEnc.atmost(A,1,vpool=pool,encoding=EncType.seqcounter).clauses:add(*row)
    def ex(A):add(*A);amo(A)
    O={};cell={(r,b):[] for r in blocks[0] for b in blocks[1]}
    for l,a in enumerate(T):
        A=[]
        for x in blocks[1-color(a[0])]:
            u=O[l,x]=pool.id(('O',l,x));A.append(u)
            for y in a:cell[min(x,y),max(x,y)].append(u)
        ex(A)
    for A in cell.values():amo(A)
    viable=set()
    for c,pts in enumerate(blocks):
        n=8+c;b=17-n;p,f=S[1-c];off=offset[1-c]
        for x in pts:
            D=options(b,p,f,b-sum(x in a for a in T))
            A=[pool.id() for _ in D];ex(A)
            for j in range(len(f)):
                u=O[off+j,x]
                U=[s for s,v in zip(A,D) if v>>j&1]
                if U:viable.add((off+j,x))
                add(-u,*U)
                for s in U:add(-s,u)
    # Choose the lex-largest owner vector, testing actual automorphisms.
    # Put the longest lines first so that early prefix comparisons propagate.
    look={v:k for k,v in enumerate(T)}
    keys=sorted(O,key=lambda z:(-len(T[z[0]]),z))
    for c,(p,f) in enumerate(S):
        for perm in automorphisms(8+c,p,f):
            im=list(E)
            for x,y in enumerate(perm):im[8*c+x]=8*c+y
            lm=[look[tuple(sorted(im[x] for x in a))] for a in T];prefix=one
            for l,x in keys:
                if (l,x) not in viable:continue
                k,y=lm[l],im[x]
                assert (k,y) in viable
                u,v=O[l,x],O[k,y]
                if u==v:continue
                add(-prefix,u,-v)
                e=pool.id()
                add(-prefix,u,v,e);add(-prefix,-u,-v,e)
                prefix=e

    def order(tag,i,j):
        assert i!=j
        return pool.id((tag,i,j)) if i<j else -pool.id((tag,j,i))
    def trans(a,b,c):add(-a,-b,c);add(a,b,-c)
    for i,j,k in C(range(len(G)),3):
        trans(order('X',i,j),order('X',j,k),order('X',i,k))
    for a in G:
        for i,j,k in C(a,3):trans(order('Y',i,j),order('Y',j,k),order('Y',i,k))
    first=max(range(len(G)),key=lambda i:len(G[i]))
    rest=[k for k in range(len(G)) if k!=first]
    for k in rest:add(order('X',first,k))
    # The circular pencil can be read in either direction with first fixed.
    # Reflection of the vertical coordinate independently fixes one Y sign.
    add(order('X',rest[0],rest[1]))
    a,b=G[first][:2];add(order('Y',a,b))
    def X(i,j):return order('X',cls[i],cls[j])
    @lru_cache(None)
    def mul(a,b):
        if a==one:return b
        if b==one:return a
        if a==b:return one
        if a==-b:return -one
        if a<0:return -mul(-a,b)
        if b<0:return -mul(a,-b)
        if a>b:return mul(b,a)
        u=pool.id()
        add(-a,-b,u);add(a,b,u);add(-a,b,-u);add(a,-b,-u)
        return u
    @lru_cache(None)
    def side(l,q):
        assert q not in T[l]
        for x in T[l]:
            if cls[x]==cls[q]:return order('Y',x,q)
        return pool.id(('above',l,q))
    @lru_cache(None)
    def sorted_det(a,b,c):
        cyc=((a,b,c),(b,c,a),(c,a,b))
        if cls[a]==cls[b]==cls[c]:return 0
        for i,j,k in cyc:
            if cls[i]==cls[j]:return -mul(order('Y',i,j),X(i,k))
        for i,j,k in cyc:
            if color(i)==color(j):
                l=line[i,j]
                return 0 if k in T[l] else mul(X(i,j),side(l,k))
        raise AssertionError
    def det(i,j,k):
        s=sorted_det(*sorted((i,j,k)))
        return -s if ((i>j)+(i>k)+(j>k))%2 else s
    for l,A in enumerate(T):
        for i,j in C(A,2):
            for q in E:
                if q not in A:
                    w=det(i,j,q);assert w
                    eq(w,mul(X(i,j),side(l,q)))
        for x in blocks[1-color(A[0])]:
            if (l,x) not in viable:continue
            u=O[l,x]
            for q in E:
                if q==x or q in A:continue
                if cls[q]==cls[x]:eq(side(l,q),order('Y',x,q),u)
                for i in A:
                    w=det(i,x,q);assert w
                    eq(w,mul(X(i,x),side(l,q)),u)

    # Strict slope comparisons, quotiented by forced monochrome collinearities.
    # A strict weak order gives precisely the signs allowed in the contraction
    # at q. Its ties are determined by the chosen owner, not pre-enumerated.
    for q in E:
        others=[i for i in E if cls[i]!=cls[q]]
        labels={i:line[q,i] if color(q)==color(i) else len(T)+i for i in others}
        K=sorted(set(labels.values()))
        def lt(a,b):return pool.id(('lt',q,a,b))
        for a,b in C(K,2):add(-lt(a,b),-lt(b,a))
        for a,b,c in permutations(K,3):add(lt(b,a),lt(c,b),-lt(c,a))
        for i,j in C(others,2):
            a,b=labels[i],labels[j]
            if a==b:continue
            u,v=lt(a,b),lt(b,a)
            if color(i)==color(j):
                z=-one if color(i)==color(q) or cls[i]==cls[j] else O[line[i,j],q]
            else:
                h,k=(i,j) if color(i)==color(q) else (j,i)
                z=O[line[q,h],k]
            add(-z,-u);add(-z,-v);add(z,u,v)
            s=det(q,i,j);assert s
            pos=mul(s,mul(X(q,i),X(q,j)))
            add(-u,pos);add(-v,-pos)
            if color(i)==color(q):
                w=mul(side(line[q,i],j),X(q,j))
                add(-u,w);add(-v,-w)
            if color(j)==color(q):
                w=mul(side(line[q,j],i),X(q,i))
                add(-u,-w);add(-v,w)
    return pool.top,sorted(F)

# Exact RUP checker with two watched literals. Keep deleted clauses, which
# can only strengthen unit propagation. Parse proof lines without iostream
# integer extraction to keep verification inside the per-run time bound.
cpp=r'''
#include <algorithm>
#include <charconv>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Check{
 vector<vector<int>> C,W; vector<int> val,T; int head=0;bool bot=false;
 Check(int n):W(2*n+2),val(n+1){}
 int idx(int x){return 2*abs(x)+(x<0);}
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
 void add(vector<int>const&c){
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
 int rows=0;vector<int>c;
 while(getline(p,s)){
  if(s.empty()||s[0]=='d')continue;c.clear();auto b=s.data(),end=b+s.size();
  for(;;){while(b<end&&*b==' ')b++;int x;auto r=from_chars(b,end,x);
   if(r.ec!=errc{}||abs(x)>n)return 3;if(!x)break;c.push_back(x);b=const_cast<char*>(r.ptr);}
  if(!ck.rup(c))return 4;rows++;ck.add(c);if(c.empty()){cout<<rows<<endl;return 0;}
 }return 5;
}
'''
root=Path(mkdtemp(prefix="sides_proofs_",dir=".")).resolve()
(root/"check.cpp").write_text(cpp);exe=root/"check"
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(root/"check.cpp"),"-o",str(exe)],check=True)
manifest=[];t0=time.monotonic();pending=list(cases)
for budget in (17,36):
    batch=pending;pending=[]
    for pos,k in enumerate(batch):
        if time.monotonic()-t0>235:
            pending.extend(batch[pos:]);break
        n,F=build(*cases[k])
        dim=(f"p cnf {n} {len(F)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            timer=Timer(budget,s.interrupt);timer.start()
            try:q=s.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            if q is None:
                pending.append(k);print("budget interruption",k,budget,flush=True);continue
            assert q is False
            pr=("\n".join(s.get_proof())+"\n").encode()
        cf=root/f"{k}.cnf";pf=root/f"{k}.drup";cf.write_bytes(dim);pf.write_bytes(pr)
        try:
            runs=subprocess.run([str(exe),str(cf),str(pf)],text=True,capture_output=True,timeout=27,check=True)
        except subprocess.TimeoutExpired:
            pending.append(k);print("proof produced but verification timed out",k,flush=True);continue
        row=[k,*cases[k],n,len(F),int(runs.stdout),sha256(dim).hexdigest(),sha256(pr).hexdigest()]
        manifest.append(row)
        for path,data in ((cf,dim),(pf,pr)):
            path.with_suffix(path.suffix+".zlib").write_bytes(zlib.compress(data,1));path.unlink()
        print("Verified direct all-owner UNSAT",row,"elapsed",round(time.monotonic()-t0,1),flush=True)
    if not pending or time.monotonic()-t0>235:break
text=json.dumps(sorted(manifest),separators=(",",":")).encode()
(root/"manifest.json").write_bytes(text)
print("Previously outstanding four: checked / outstanding",len(manifest),pending,
      "new checked additions",sum(x[5] for x in manifest),"manifest SHA-256",sha256(text).hexdigest())
```
