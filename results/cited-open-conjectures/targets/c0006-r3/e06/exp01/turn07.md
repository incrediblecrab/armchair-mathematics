```python
from pathlib import Path
import tempfile, subprocess, shutil, time
from itertools import combinations
from functools import lru_cache
import hashlib, threading
from pysat.solvers import Glucose4, Minisat22

# Enumerate necessary tight-pivot row masks. In addition to single blue
# neighbours, test EVERY ORDERED PAIR of blue-neighbour insertions by
# unit propagation of the defining copy clauses. At a completed row,
# apply all 64 peel capacity bounds to the maximal possible blue graph.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_set>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
const int n=25;
struct Cl{unsigned char len,bad;unsigned short e[7];};
vector<Cl> db[18];
int id(int a,int b){return 25*min(a,b)+max(a,b);}
void init(int q){
 if(!db[q].empty())return;
 for(U m=0;m<(1u<<q);++m){
  int t=pc(m);if(t!=4&&t!=8)continue;
  int p[8],j=0;for(U u=m;u;u&=u-1)p[j++]=lb(u);
  Cl c{};c.bad=t==4?1:2;c.len=t==4?4:7;
  if(t==4)for(int i=0;i<4;i++)c.e[i]=id(p[i],p[(i+1)%4]);
  else {int s[]={0,7,1,6,2,5,3,4};for(int i=0;i<7;i++)c.e[i]=id(p[s[i]],p[s[i+1]]);}
  db[q].push_back(c);
 }
}
struct Type{int k,right,mode;};
struct Board{U b[25]{},r[25]{};};
int word,cut;
bool close(vector<Type> ts,Board &ans){
 int q=15+ts.size();init(q);
 vector<int>L,R;
 for(int k=0;k<=14;k++){
  for(int z=0;z<(int)ts.size();z++)if(ts[z].k==k)(ts[z].right?R:L).push_back(15+z);
  if(k<14)(k<cut?R:L).push_back(k);
 }
 L.push_back(14);L.insert(L.end(),R.begin(),R.end());
 int p[25];for(int i=0;i<q;i++)p[L[i]]=i;
 unsigned char C[625]={};
 auto cell=[&](int a,int b)->unsigned char&{return C[id(p[a],p[b])];};
 for(int a=0;a<14;a++){
  cell(14,a)=1;
  for(int b=a+1;b<14;b++)if(!((word>>a&1)&&!(word>>b&1)))cell(a,b)=2;
 }
 for(int z=0;z<(int)ts.size();z++){
  auto t=ts[z];cell(14,15+z)=2;
  for(int a=0;a<14;a++)if(t.mode?(a>=t.k):(a<t.k))cell(15+z,a)=2;
 }
 bool change;
 do{
  change=false;
  for(auto &cl:db[q]){
   int u=-1,i;
   for(i=0;i<cl.len;i++){int e=cl.e[i];
    if(C[e]==cl.bad)continue;
    if(C[e]||u!=-1)break;u=e;
   }
   if(i==cl.len){if(u<0)return false;C[u]=3-cl.bad;change=true;}
  }
 }while(change);
 for(int a=0;a<q;a++)for(int b=a+1;b<q;b++){
  int x=cell(a,b);if(!x)continue;
  U *h=x==2?ans.b:ans.r;h[a]|=1u<<b;h[b]|=1u<<a;
 }
 return true;
}
bool economical(const Board &s,int q,int budget){
 int excess=0;
 for(int i=0;i<q;i++){
  if(pc(s.r[i])>14)return false;
  excess+=max(0,pc(s.b[i])-10);
 }
 return excess<=budget;
}
struct Matrix{U row[25]{},col[25]{};};
int missing(const Matrix &s,int o,int i,int d,int left){
 if(d==6)return 0;
 int worst=0;
 for(int end=0;end<2;end++){
  Matrix t=s;int hit=0;
  bool cols=end?(i%2!=0):(o%2==0);
  bool high=end?(i%2!=0):(o%2!=0);
  for(int a=0;a<25;a++){
   U h=cols?s.col[a]:s.row[a];if(!h)continue;hit++;
   int b=high?31-__builtin_clz(h):lb(h);
   int x=cols?b:a,y=cols?a:b;
   t.row[x]&=~(1u<<y);t.col[y]&=~(1u<<x);
  }
  int miss=24-d-hit;
  if(miss>left)return miss;
  worst=max(worst,miss+missing(t,o+!end,i+end,d+1,left-miss));
  if(worst>left)break;
 }
 return worst;
}
bool bluepath(const Board &s,const int *p){
 // p maps linear positions to abstract vertex labels.
 int L[25],R[25];fill(L,L+25,1);fill(R,R+25,1);
 for(int d=1;d<25;d++)for(int a=0;a+d<25;a++){
  int old=L[a];
  if(s.b[p[a]]>>p[a+d]&1){L[a]=max(old,1+R[a+1]);R[a]=max(R[a+1],1+old);}
  else R[a]=R[a+1];
  if(L[a]>=8)return true;
 }
 return false;
}
vector<Type> types;
vector<Board> singles;
struct Pair{bool ok=false;Board s;};
Pair two[40][40];
int chosen[10];long long nodes=0,full=0,computations=0,marked=0;
unordered_set<U> rows[3][25];
bool complete=true;
auto started=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
void dfs(int used,const Board &s){
 if(!complete)return;
 if((++nodes%8192)==0&&elapsed()>145){complete=false;return;}
 if(used==10){
  full++;
  int cyc[24],l=0,right=cut;
  U mask=0;
  for(int k=0;k<=14;k++){
   for(int a=0;a<10;a++){auto t=types[chosen[a]];if(t.k!=k)continue;
    mask|=1u<<l;cyc[l++]=15+a;right+=t.right;
   }
   if(k<14)cyc[l++]=k;
  }
  int v=24-right;
  int e=0;for(int a=0;a<25;a++)e+=max(0,pc(s.b[a])-10);
  int eligible=0;
  for(int b=0;b<3;b++)if(e<=8-2*b&&!rows[b][v].count(mask))eligible|=1<<b;
  if(!eligible)return;
  computations++;
  int p[25],j=0;
  for(int a=right;a<24;a++)p[j++]=cyc[a];
  p[j++]=14;for(int a=0;a<right;a++)p[j++]=cyc[a];
  if(bluepath(s,p))return;
  Matrix H;
  for(int a=0;a<25;a++)for(int b=a+1;b<25;b++){
   U common=s.r[p[a]]&s.r[p[b]];
   if(common){
    U inside=0;for(int k=a+1;k<b;k++)inside|=1u<<p[k];
    if((common&inside)&&(common&~inside))return;
   }
   if(!(s.r[p[a]]>>p[b]&1)){H.row[a]|=1u<<b;H.col[b]|=1u<<a;}
  }
  int miss=missing(H,0,0,0,2);
  for(int b=0;b<3;b++)if((eligible>>b&1)&&miss<=b)rows[b][v].insert(mask);
  return;
 }
 for(int t=0;t<(int)types.size();t++){
  auto z=types[t];
  if(used){auto last=types[chosen[used-1]];
   if(z.k<last.k||(z.k==last.k&&z.right>last.right))continue;}
  bool ok=true;
  for(int a=0;a<used;a++)if(!two[chosen[a]][t].ok){ok=false;break;}
  if(!ok)continue;
  int y=15+used;Board b=s;
  auto merge=[&](const Board &w,int u,int x,int v,int z){
   // Black/white masks for the fourteen red slots and pivot have fixed labels.
   for(int j=0;j<15;j++){
    b.b[j]|=w.b[j]&32767;b.r[j]|=w.r[j]&32767;
   }
   auto copy=[&](int from,int to){
    U blue=w.b[from]&32767,red=w.r[from]&32767;
    b.b[to]|=blue;b.r[to]|=red;
    while(blue){b.b[lb(blue)]|=1u<<to;blue&=blue-1;}
    while(red){b.r[lb(red)]|=1u<<to;red&=red-1;}
   };
   copy(u,x);
   if(v<0)return;
   copy(v,z);
   for(int col=0;col<2;col++)if((col?w.r[u]:w.b[u])>>v&1){
    U *h=col?b.r:b.b;h[x]|=1u<<z;h[z]|=1u<<x;
   }
  };
  if(!used)merge(singles[t],15,y,-1,-1);
  for(int a=0;a<used;a++)merge(two[chosen[a]][t].s,15,15+a,16,y);
  for(int a=0;a<=y;a++)if(b.r[a]&b.b[a]){ok=false;break;}
  if(!ok||!economical(b,y+1,8))continue;
  chosen[used]=t;dfs(used+1,b);
 }
}
int main(int argc,char **argv){
 int pairtest=0,pairpass=0;
 for(word=0;word<16384&&complete;word++){
  if(pc(word)!=7)continue;
  bool ballot=true;for(int j=1;j<=14;j++)if(2*pc(word% (1<<j))<j)ballot=false;
  if(!ballot)continue;
  for(cut=0;cut<=14&&complete;cut++){
   Board root;if(!close({},root))continue;
   marked++;
   types.clear();singles.clear();
   for(int k=0;k<=14;k++)for(int right=1;right>=0;right--)for(int m=0;m<2;m++){
    if(right?k>cut:k<cut)continue;
    Type t{k,right,m};Board s;if(!close({t},s))continue;
    types.push_back(t);singles.push_back(s);
   }
   if(types.size()>40)abort();
   for(int a=0;a<(int)types.size();a++)for(int b=0;b<(int)types.size();b++){
    auto x=types[a],y=types[b];auto &p=two[a][b];p=Pair{};
    if(x.k>y.k||(x.k==y.k&&x.right<y.right))continue;
    pairtest++;
    p.ok=close({x,y},p.s)&&economical(p.s,17,8);
    pairpass+=p.ok;
   }
   dfs(0,root);
  }
 }
 printf("complete %d templates %lld pair-tests %d pair-pass %d nodes %lld full %lld host-tests %lld seconds %.2f\n",complete,marked,pairtest,pairpass,nodes,full,computations,elapsed());
 for(int b=0;b<3;b++){
  printf("m=%d row-mask counts",129-b);for(auto &h:rows[b])printf(" %zu",h.size());puts("");
 }
 if(!complete)return 2;
 FILE *f=fopen(argv[1],"wb");if(!f)return 3;
 for(auto &r:rows)for(auto &h:r){
  U size=h.size();fwrite(&size,4,1,f);
  vector<U> val(h.begin(),h.end());sort(val.begin(),val.end());
  fwrite(val.data(),4,size,f);
 }
 fclose(f);
}
'''

class F:
    def __init__(self):
        self.nv=1; self.C=[[1]]; self.g={}
        self.B={e:self.new() for e in combinations(range(25),2)}
        self.lines={}
        for op in "TRLB":
            d={}
            for e in sorted(self.B,reverse=op in "RB"):
                d.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(d.values())
    def new(self):
        self.nv+=1
        return self.nv
    def c(self,*ls):
        if 1 not in ls:self.C.append([x for x in ls if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1 or a==b:return b
        if b==1:return a
        k=(a,b) if a<b else (b,a)
        if k not in self.g:
            z=self.g[k]=self.new()
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.g[k]
    def OR(self,a,b):return -self.AND(-a,-b)
    def advance(self,h,x):
        return [1]+[self.OR(h[k],self.AND(x,h[k-1])) for k in range(1,len(h))]
    def step(self,S,op,dp=False):
        child,hit={},[]
        for line in self.lines[op]:
            h=-1
            for e in line:
                old=S.get(e,-1);z=self.AND(self.B[e] if dp else old,h)
                if z!=-1:child[e]=z
                h=self.OR(h,old)
            if h!=-1:hit.append(h)
        return child,hit
    def build(self,m,rows):
        B=lambda i,j:self.B[min(i,j),max(i,j)]
        for a,b,c,d in combinations(range(25),4):self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        P=self.B
        for op in "TRTRTR":P=self.step(P,op,True)[0]
        for x in P.values():self.c(-x)
        budget=129-m
        def rec(S,o,i,h):
            if o+i==6:
                for x in S.values():self.c(-x)
                self.c(h[-1]);return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit=self.step(S,op);hh=h
                assert len(hit)==24-o-i
                for z in hit:
                    self.c(z,-hh[-1])
                    if budget:hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.B,0,0,[1]+[-1]*budget)
        D=2*m-250;ex=[]
        for v in range(25):
            X=[B(v,(v+d)%25) for d in range(1,25)]
            h=[1]+[-1]*(11+D)
            for x in X:h=self.advance(h,x)
            self.c(h[10]);self.c(-h[11+D]);ex.extend(h[11:11+D])
            @lru_cache(None)
            def trie(k,ws):
                if not ws:return -1
                if k==24:return 1
                lo=trie(k+1,tuple(w>>1 for w in ws if not w&1))
                hi=trie(k+1,tuple(w>>1 for w in ws if w&1))
                if lo==hi:return lo
                return self.OR(self.AND(-X[k],lo),self.AND(X[k],hi))
            self.c(h[11],trie(0,rows[v]));trie.cache_clear()
        h=[1]+[-1]*(D+1)
        for x in ex:h=self.advance(h,x)
        self.c(h[D]);self.c(-h[D+1])

def run(m,rows,seconds):
    f=F();f.build(m,rows)
    dig=hashlib.sha256()
    for c in f.C:dig.update((" ".join(map(str,c))+" 0\n").encode())
    print(m,"base",f.nv,len(f.C),dig.hexdigest(),flush=True)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=threading.Timer(seconds,s.interrupt);timer.start()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print(m,"result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None:return
        if ans:
            model=set(s.get_model());blue={e for e,x in f.B.items() if x in model}
            bits="".join("0" if e in blue else "1" for e in f.B)
            red=sum(not any(x in blue for x in ((a,b),(b,c),(c,d),(a,d))) for a,b,c,d in combinations(range(25),4))
            paths=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))) for a,b,c,d,e,f,g,h in combinations(range(25),8))
            print("300 bits lex red=1 MSB-first",f"{int(bits,2):075x}","exact counts",len(blue),red,"/12650",paths,"/1081575",flush=True)
            assert (len(blue),red,paths)==(m,0,0)
            return
        proof=s.get_proof() or []
    with Minisat22() as ck:
        used=0
        for c in f.C:
            if not ck.add_clause(c,no_return=False):break
        else:
            for line in [*proof,"0"]:
                t=line.split()
                if not t or t[0]=="d":continue
                assert t[-1]=="0";c=list(map(int,t[:-1]))
                ok,_=ck.propagate(assumptions=[-x for x in c])
                assert not ok,("not RUP",used+1)
                used+=1
                if not c or not ck.add_clause(c,no_return=False):break
            else:raise ValueError("no contradiction")
    print("PROOF-CHECKED",m,"RUP additions",used,"proof SHA256",hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)

import struct
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"rows.cpp";exe=Path(td)/"rows";out=Path(td)/"rows.bin"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    result=subprocess.run([str(exe),str(out)])
    if result.returncode==0:
        data=out.read_bytes();print("complete row tables SHA256",hashlib.sha256(data).hexdigest(),flush=True)
        pos=0
        for m in (129,128,127):
            rows=[]
            for v in range(25):
                count=struct.unpack_from("=I",data,pos)[0];pos+=4
                rows.append(struct.unpack_from(f"={count}I",data,pos));pos+=4*count
            remaining=278-(time.monotonic()-start)
            if remaining>8:run(m,rows,min(110,max(1,remaining/(m-126)-3)))
        assert pos==len(data)
    else:
        print("No partial row table used for exclusion.",flush=True)
```
