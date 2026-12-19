```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from threading import Timer
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, shutil, subprocess
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 279
path = (0,8,1,7,2,6,3,5,4)
pairs = [tuple(sorted(t)) for t in zip(path,path[1:])]
good = [set(range(1<<m)) for m in range(9)]
good.append({w for w in range(512) if any(not (w>>a&1) and w>>b&1 for a,b in pairs)})
for m in range(10,17):
    good.append({w for w in range(1<<m)
                 if all(((w % (1<<i)) | ((w>>(i+1))<<i)) in good[-1] for i in range(m))})
# Minimal DFA for all admissible entire red-neighbour words, not just
# words on the forced prefix. State 0 is the rejection state.
trans = [(0,0)]
index = {}
nextlayer = {}
for m in range(16,-1,-1):
    layer = {}
    for w in sorted(good[m]):
        key = (nextlayer.get(w,0),nextlayer.get(w+(1<<m),0))
        if key not in index:
            index[key]=len(trans); trans.append(key)
        layer[w]=index[key]
    nextlayer=layer
initial=nextlayer[0]
print("Neighbour-word DFA: states including rejection",len(trans),
      "accepted by degree",list(map(len,good)),flush=True)

def build(n,q):
    V=range(1,n+1)
    E={ab:i for i,ab in enumerate(combinations(V,2),1)}
    top=T=len(E)+1; cl=[[T]]
    def fresh():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        x=fresh()
        add(-a,x); add(-b,-c,x); add(-x,a,b); add(-x,a,c)
        return x
    def cap(xs,k):
        nonlocal top
        if k>=len(xs): return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left: return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    add(-E[1,2]); add(-E[q,n])
    for i in range(1,q): add(E[i,n])
    cap([E[i,n] for i in range(q+1,n)],17-q)
    for i in range(max(q+1,3),n):
        h=D(True,7,i,n-1)
        add(-h,E[i,n]); add(h,-E[i,n])
    for i in range(3,n): add(-D(True,9,i,n))
    for a,b,c,d in combinations(V,4):
        if (a,b)!=(1,2): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    seen=-T; units={}; hs=[]
    for j in range(3,n+1):
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        if h6!=-T: hs.append(h6)
        x,y=E[1,j],E[2,j]
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        if j<n:
            add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        hit=gate(-T,h6,-y); units[j]=[hit,-seen]
        seen=gate(seen,hit,T)
    add(seen)
    cap([-h for h in hs],len(hs)-(n-2-17))
    for v in (n,1,2):
        U=list(range(v+1,n+1))+list(range(1,v))
        sink={i:fresh() for i in U}
        def edge(a,b): return E[min(a,b),max(a,b)]
        for a,b in combinations(U,2):
            add(-edge(v,a),-edge(a,b),sink[b])
            add(-edge(v,b),-edge(a,b),-sink[a])
        for sign in (-1,1):
            cap([gate(-T,edge(v,i),sign*sink[i]) for i in U],8)
        # For v=2, vertex 1 is not a red neighbour; the other two
        # neighbourhoods are already read in the natural order as well.
        # Reachability implications suffice because the input fixes the run.
        old={initial:T}
        for i in U:
            r=edge(v,i); b=sink[i]
            red=not ((v in (1,2) and i in (1,2)) or
                     (v==n and (i==q or (i>max(q,2) and n-i<7))))
            blue=not(v==n and i<q)
            nxt=set(old) if blue else set()
            if red:
                nxt.update(t for s in old for t in trans[s] if t)
            new={s:fresh() for s in sorted(nxt)}
            for s,x in old.items():
                lo,hi=trans[s]
                if blue: add(-x,r,new[s])
                if red:
                    add(-x,-r,b,new.get(lo,-T))
                    add(-x,-r,-b,new.get(hi,-T))
            old=new
    D.cache_clear()
    return cl,top,E,units

# Independent forward reverse-unit-propagation checker. It only retains
# original clauses or clauses already established by a unit conflict.
checker = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct C { vector<int> a; bool live=true; };
vector<C> cs; vector<vector<int>> watch;
vector<int> val,trail; size_t head=0; bool bottom=false;
unordered_map<uint64_t,int> learned;
int ix(int a){return 2*abs(a)+(a<0);}
int value(int a){return a>0?val[a]:-val[-a];}
bool put(int a){if(value(a))return value(a)>0;val[abs(a)]=a>0?1:-1;trail.push_back(a);return true;}
bool prop(){
 while(head<trail.size()){
  int f=-trail[head++];
  auto &w=watch[ix(f)];
  for(size_t i=0;i<w.size();){
   int id=w[i]; C &c=cs[id];
   if(!c.live){w[i]=w.back();w.pop_back();continue;}
   auto &a=c.a;
   if(a[1]==f)swap(a[0],a[1]);
   if(a[0]!=f)abort();
   if(value(a[1])>0){++i;continue;}
   size_t k=2;while(k<a.size()&&value(a[k])<0)++k;
   if(k<a.size()){
    swap(a[0],a[k]);watch[ix(a[0])].push_back(id);w[i]=w.back();w.pop_back();
   }else{if(!put(a[1]))return false;++i;}
  }
 }
 return true;
}
uint64_t key(const vector<int>& a){
 uint64_t k=a.size();
 for(int x:a){uint64_t z=ix(x)+0x9e3779b97f4a7c15ULL;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
 z=(z^(z>>27))*0x94d049bb133111ebULL;k^=z^(z>>31);}return k;
}
void insertc(vector<int> a,bool learn){
 if(bottom)return;
 uint64_t k=learn?key(a):0;
 for(int x:a)if(value(x)>0)return;
 a.erase(remove_if(a.begin(),a.end(),[](int x){return value(x)<0;}),a.end());
 if(a.empty()){bottom=true;return;}
 if(a.size()==1){bottom=!put(a[0])||!prop();return;}
 int id=cs.size();watch[ix(a[0])].push_back(id);watch[ix(a[1])].push_back(id);
 cs.push_back({move(a),true});if(learn)learned[k]=id;
}
int main(int argc,char**argv){
 ifstream cnf(argv[1]),pr(argv[2]); string p,t;int n,m;
 cnf>>p>>t>>n>>m;val.resize(n+1);watch.resize(2*n+2);
 for(int i=0;i<m;i++){vector<int>a;int x;while(cnf>>x&&x)a.push_back(x);insertc(a,false);}
 string s;int adds=0;
 while(getline(pr,s)){
  if(s.empty())continue;
  istringstream in(s);bool del=s[0]=='d';if(del)in>>p;
  vector<int>a;int x;bool zero=false;
  while(in>>x){if(!x){zero=true;break;}if(abs(x)>n)return 3;a.push_back(x);}
  if(!zero)return 4;
  if(del){auto it=learned.find(key(a));if(it!=learned.end()){cs[it->second].live=false;learned.erase(it);}continue;}
  bool conflict=bottom;size_t base=trail.size();
  for(int z:a)if(!conflict&&!put(-z))conflict=true;
  if(!conflict)conflict=!prop();
  while(trail.size()>base){val[abs(trail.back())]=0;trail.pop_back();}head=base;
  if(!conflict){cout<<"NOT-RUP "<<adds+1<<"\n";return 1;}
  ++adds;if(a.empty()){cout<<"CHECKED-EMPTY "<<adds<<"\n";return 0;}
  insertc(a,true);
 }
 cout<<"NO-EMPTY\n";return 2;
}
'''
def cert(E,model):
    pos=set(model); V=range(1,29)
    r={ab:v in pos for ab,v in E.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

with TemporaryDirectory(prefix="normalized-rup-") as tmp:
    root=Path(tmp); exe=root/"check"
    cxx=shutil.which("g++") or shutil.which("clang++")
    if cxx:
        (root/"check.cc").write_text(checker)
        subprocess.run([cxx,"-O3","-std=c++17",str(root/"check.cc"),"-o",str(exe)],check=True)
        for text,expected in [("p cnf 2 2\n1 2 0\n-1 0\n",1),
                              ("p cnf 2 3\n1 2 0\n-1 0\n-2 0\n",0)]:
            (root/"f").write_text(text); (root/"p").write_text("0\n")
            assert subprocess.run([str(exe),str(root/"f"),str(root/"p")],capture_output=True).returncode==expected
    for q,p,secs in [(15,None,45),(14,None,68),(13,None,70),(13,27,19),(12,27,18),(1,28,21)]:
        if monotonic()>deadline-10: break
        cl,top,E,units=build(28,q)
        if p is not None: cl.extend([a] for a in units[p])
        print("q,p",q,p if p else "ANY-FINITE","variables,clauses",top,len(cl),flush=True)
        with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
            timer=Timer(max(1,min(secs,deadline-monotonic()-5)),s.interrupt);timer.start()
            try: ans=s.solve_limited(expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            print({True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],"conflicts",s.accum_stats()['conflicts'],flush=True)
            if ans:
                cert(E,s.get_model());break
            if ans is False and cxx:
                with (root/"f").open("w") as out:
                    print("p cnf",top,len(cl),file=out)
                    for c in cl: print(*c,0,file=out)
                proof=s.get_proof()
                with (root/"p").open("w") as out:
                    for line in proof: print(line,file=out)
                    if not proof or proof[-1].strip()!="0": print("0",file=out)
                del proof
                print("sha256 CNF/proof",*(hashlib.file_digest((root/f).open("rb"),"sha256").hexdigest()
                                           for f in ("f","p")),flush=True)
                try:
                    res=subprocess.run([str(exe),str(root/"f"),str(root/"p")],capture_output=True,
                                       text=True,timeout=max(1,min(48,deadline-monotonic())))
                    print("audit",res.returncode,res.stdout.strip(),flush=True)
                except subprocess.TimeoutExpired:
                    print("audit UNCHECKED-TIMEOUT",flush=True)
```
