```python
from ctypes import *
from ctypes.util import find_library
from itertools import permutations
from collections import Counter
from multiprocessing import get_context
from time import monotonic
import os, re, shutil, subprocess, tempfile

# Unbounded t: strengthen the histogram relaxation by concatenating
# arbitrarily many nested blue biclique segments, then a blue clique.
A = "ABCDE"
K = ("AB","AC","BE","CD","DE")
G = [1<<i for i in range(5)]
for a,b in K:
    i,j = A.index(a),A.index(b)
    G[i] |= 1<<j
    G[j] |= 1<<i
def mask(s):
    return sum(1<<A.index(a) for a in s)

source = r"""
#include <algorithm>
#include <vector>
#include <array>
#include <cstring>
#include <tuple>
using namespace std;
struct Move { int u,v,l,r,odd,cl; };
static int nb[32], ix[32], gs[32], ng, P[20][32], H[20][20][2][32];
static Move M[20][20][2][32];
struct Root {int val; Move mv;};
static vector<Root> roots;
extern "C" int cert(const int *g, const int *cells, int target, int *out, int limit) {
  ng=0; roots.clear(); memset(P,0,sizeof(P));
  bool used[32]={}; used[31]=true;
  for(int s=1;s<32;s++){
    nb[s]=31;
    for(int k=0;k<5;k++)if((s>>k)&1)nb[s]&=g[k];
    if(nb[s])used[nb[s]]=true;
  }
  for(int x=1;x<32;x++)if(used[x]){ix[x]=ng;gs[ng++]=x;}
  for(int z=0;z<19;z++)for(int s=1;s<32;s++){
    P[z+1][s]=P[z][s];
    for(int k=0;k<5;k++)if((s>>k)&1)P[z+1][s]+=cells[5*z+k];
  }
  int best[32]; Move mv[32];
  for(int d=0;d<=19;d++)for(int i=0;i+d<=19;i++){
    int j=i+d;
    for(int side=0;side<2;side++){
      for(int l=1;l<32;l++) {
        best[l]=-1;
        if((nb[l]&l)==l){
          best[l]=P[j][l]-P[i][l];mv[l]={i,j,0,0,0,l};
        }
      }
      for(int u=i;u<=j;u++)for(int v=u;v<=j;v++){
        if(u==i && v==j)continue;
        int I=side?v:i,J=side?j:u, U=side?i:v,V=side?u:j;
        for(int l=1;l<32;l++){
          int x=P[J][l]-P[I][l];
          if(!x || !nb[l])continue;
          for(int r=nb[l];r;r=(r-1)&nb[l]){
            int y=P[V][r]-P[U][r];
            for(int odd=0;odd<=1;odd++){
              int h=2*min(x,y+odd)-odd;
              if(h<=0)continue;
              int value=h+H[u][v][side^odd][ix[nb[odd?l:r]]];
              Move z={u,v,l,r,odd,0};
              if(value>best[l]){best[l]=value;mv[l]=z;}
              if(!side && d==19 && value>target)roots.push_back({value,z});
            }
          }
        }
      }
      for(int t=0;t<ng;t++){
        int allow=gs[t],value=0;
        Move z={i,j,0,0,0,0};
        for(int l=allow;l;l=(l-1)&allow)if(best[l]>value){value=best[l];z=mv[l];}
        H[i][j][side][t]=value; M[i][j][side][t]=z;
      }
    }
  }
  if(H[0][19][0][ix[31]]<=target)return 0;
  sort(roots.begin(),roots.end(),[](auto &a,auto &b){return a.val>b.val;});
  if(roots.empty())return -1;
  int n=min(limit,(int)roots.size());
  for(int k=0;k<n;k++){
    // Half the cuts use the strongest paths, half cover diverse roots.
    int idx=k<n/2?k:(int)((long long)(k-n/2)*roots.size()/max(1,n-n/2));
    Move z=roots[idx].mv;
    int *p=out+k*135;
    int i=0,j=19,side=0,len=0;
    while(z.l){
      int a[6]={z.u,z.v,z.l,z.r,z.odd,0};
      memcpy(p+1+6*len++,a,sizeof(a));
      i=z.u;j=z.v; side^=z.odd;
      z=M[i][j][side][ix[nb[z.odd?z.l:z.r]]];
    }
    int a[6]={i,j,0,0,0,z.cl};
    memcpy(p+1+6*len++,a,sizeof(a));p[0]=len;
  }
  return n;
}
"""

def orders():
    for p in ("ABDCE","ABDEC"):
        for q in ("DCEAB","DCEBA","DEABC","DEACB","DEBAC","DEBCA","DECAB","DECBA"):
            r=q[::-1]
            def merge(i,j,s):
                if i==j==5:
                    yield s
                if i<5:
                    yield from merge(i+1,j,s+p[i])
                if j<5 and r[j] in p[:i]:
                    yield from merge(i,j+1,s+r[j].lower())
            yield from merge(0,0,"")

def plus(xs):
    xs=[str(x) for x in xs if str(x)!="0"]
    return "0" if not xs else xs[0] if len(xs)==1 else "(+ "+" ".join(xs)+")"

def score(w):
    R=[1]*len(w)
    best=0
    for i in reversed(range(len(w))):
        l=1
        for j in range(i+1,len(w)):
            if G[w[i]] & (1<<w[j]):
                l,R[j]=max(l,R[j]+1),max(R[j],l+1)
        best=max(l,best)
    return best

def init(lib):
    global C,Z,config,delconfig,context,drop,ev
    C=CDLL(lib).cert
    ptr=POINTER(c_int)
    C.argtypes=[ptr,ptr,c_int,ptr,c_int]
    C.restype=c_int
    path=find_library("z3")
    if not path:
        import z3
        path=os.path.join(os.path.dirname(z3.__file__),"lib","libz3.so")
    Z=CDLL(path)
    def f(name,args,ret):
        v=getattr(Z,name); v.argtypes=args; v.restype=ret
        return v
    config=f("Z3_mk_config",[],c_void_p)
    delconfig=f("Z3_del_config",[c_void_p],None)
    context=f("Z3_mk_context",[c_void_p],c_void_p)
    drop=f("Z3_del_context",[c_void_p],None)
    ev=f("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)

def work(s):
    cfg=config();ctx=context(cfg);delconfig(cfg)
    def cmd(x):
        return ev(ctx,x.encode()).decode().strip()
    try:
        vs=[]
        cells=[[None]*5 for _ in range(19)]
        for h,a in enumerate(s):
            cells[2*h][A.index(a.upper())]="1"
            for k,b in enumerate(A):
                if h<9 and b in s[:h+1] and b.lower() not in s[:h+1]:
                    v="v%d%s"%(h,b)
                    cells[2*h+1][k]=v
                    vs.append(v)
        expr={}
        def ex(i,j,l):
            key=i,j,l
            if key not in expr:
                expr[key]=plus(cell[k] for cell in cells[i:j] for k in range(5)
                               if l>>k&1 and cell[k])
            return expr[key]
        cmd("(set-option :timeout 1600)\n(set-logic QF_LIA)\n"
            +"(declare-const t Int)(assert (>= t 2))\n"
            +"\n".join("(declare-const %s Int)(assert (>= %s 0))"%(v,v) for v in vs)
            +"\n"+"\n".join("(assert (= %s t))"%ex(0,19,1<<k) for k in range(5)))
        seen=set()
        buf=(c_int*(135*110))()
        tic=monotonic()
        for step in range(120):
            status=cmd("(check-sat)")
            if status!="sat":
                return s,status,step,len(seen),None
            vals={v:int(x) for v,x in re.findall(r"\((\w+)\s+(\d+)\)",
                        cmd("(get-value (t "+" ".join(vs)+"))"))}
            vals.update({"1":1,None:0})
            t=vals["t"]
            if t>10000000:
                return s,"large histogram",step,len(seen),t
            counts=[vals[v] for cell in cells for v in cell]
            n=C((c_int*5)(*G),(c_int*95)(*counts),2*t,buf,110)
            if n==0:
                w=([k for cell in cells for k in range(5) for _ in range(vals[cell[k]])]
                   if t<=200 else None)
                val=score(w) if w else None
                if val==2*t:
                    return s,"VERIFIED HIT",step,len(seen),(t,"".join(A[k] for k in w),val)
                return s,"escape",step,len(seen),(t,val)
            assert n>0
            cuts=set()
            for a in range(n):
                base=135*a
                i,j,side=0,19,0
                terms,guards=[],set()
                actual=0
                def amount(i,j,g):
                    return sum(counts[5*z+k] for z in range(i,j) for k in range(5) if g>>k&1)
                for b in range(buf[base]):
                    u,v,l,r,odd,cl=buf[base+1+6*b:base+7+6*b]
                    if not l:
                        terms.append(ex(i,j,cl))
                        actual+=amount(i,j,cl)
                        break
                    I,J,U,V=(v,j,i,u) if side else (i,u,v,j)
                    x,y=ex(I,J,l),ex(U,V,r)
                    xc,yc=amount(I,J,l),amount(U,V,r)
                    assert xc>=1 and (odd or yc>=1)
                    actual+=2*min(xc,yc+odd)-odd
                    for term in [x]+([] if odd else [y]):
                        if not term.isdigit():
                            guards.add("(= %s 0)"%term)
                    Y=plus([y,odd])
                    mi="(ite (<= %s %s) %s %s)"%(x,Y,x,Y)
                    terms.append("(- (* 2 %s) %s)"%(mi,odd))
                    i,j,side=u,v,side^odd
                assert actual>2*t
                cond="(<= %s (* 2 t))"%plus(terms)
                cut="(assert %s)"%(("(or "+" ".join(sorted(guards))+" "+cond+")") if guards else cond)
                cuts.add(cut)
            cuts-=seen
            assert cuts
            seen.update(cuts)
            cmd("\n".join(sorted(cuts)))
            if monotonic()-tic>5:
                return s,"time limit",step+1,len(seen),None
        return s,"round limit",120,len(seen),None
    finally:
        drop(ctx)

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as d:
        cc=shutil.which("g++") or shutil.which("clang++")
        lib=os.path.join(d,"hist.so")
        subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",lib],
                       input=source,text=True,check=True)
        todo=list(orders())
        assert len(todo)==len(set(todo))==168
        # The all-first-then-all-last interleavings furnished most of the
        # previous relaxation's escapes; process them first.
        todo.sort(key=lambda s:(not s[:5].isupper(),s))
        start=monotonic()
        totals=Counter(); survivors=[]; unknown=[]
        with get_context("fork").Pool(2,initializer=init,initargs=(lib,)) as pool:
            result=pool.imap_unordered(work,todo)
            for _ in todo:
                left=260-(monotonic()-start)
                if left<=0:
                    break
                try:
                    s,status,n,ncuts,v=result.next(timeout=left)
                except TimeoutError:
                    break
                except __import__("multiprocessing").TimeoutError:
                    break
                totals[status]+=1
                if status=="escape": survivors.append((s,n,v))
                elif status!="unsat": unknown.append((s,status,n,v))
                if status=="VERIFIED HIT":
                    print(s,status,v,flush=True)
                    break
                if sum(totals.values())%40==0:
                    print("progress",dict(totals),flush=True)
        print("all-t nested biclique histogram relaxation",dict(totals),
              "not finished",168-sum(totals.values()))
        print("relaxation escapes (order, rounds, (t, sorted-gap maximum))",sorted(survivors))
        print("unresolved",sorted(unknown))
```
