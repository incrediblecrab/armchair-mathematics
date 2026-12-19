```python
import subprocess, tempfile, shutil, struct, hashlib, threading, time
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Glucose4, Minisat22

# For m=129, propagate mandatory survivors BACK through all shared peel
# prefixes. Also close the partial board under the original copy clauses
# after EACH pivot-neighbour insertion, not just one or two insertions.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t;
using Row=array<U,25>;
int pop(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
int hi(U x){return 31-__builtin_clz(x);}
U bit(int i){return 1u<<i;}
U low(int k){return bit(k)-1;}
struct Board {int n=0,key[25]{};Row r{},b{},out{},in{};};
bool put(Row &s,int i,U x){
 x &= ~(s[i]|bit(i)); if(!x)return false;
 s[i]|=x;for(;x;x&=x-1)s[lo(x)]|=bit(i);
 return true;
}
bool dir(Board &s,int i,int j){
 if(s.out[i]&bit(j))return false;
 s.out[i]|=bit(j);s.in[j]|=bit(i);return true;
}
struct Mat {Row r{},c{};};
void mset(Mat &m,int i,int j){m.r[i]|=bit(j);m.c[j]|=bit(i);}
bool peel(const Mat &s,int o,int i,Mat &required){
 if(o+i==6)return true;
 for(int end=0;end<2;end++){
  bool col=end?bool(i%2):!(o%2), high=end?bool(i%2):bool(o%2);
  Mat t=s,needs;int hits=0;
  for(int a=0;a<25;a++){
   U h=col?s.c[a]:s.r[a];if(!h)continue;hits++;
   int b=high?hi(h):lo(h),x=col?b:a,y=col?a:b;
   t.r[x]&=~bit(y);t.c[y]&=~bit(x);
   if(!(h&(h-1)))mset(required,x,y);
  }
  if(hits!=24-o-i)return false;
  if(!peel(t,o+!end,i+end,needs))return false;
  for(int a=0;a<25;a++){
   U u=col?needs.c[a]:needs.r[a];if(!u)continue;
   // The closest required survivor to the peeled end must have support.
   int b=high?hi(u):lo(u);
   U prior=(col?s.c[a]:s.r[a])&(high?~low(b+1):low(b));
   if(!prior)return false;
   if(!(prior&(prior-1))){int k=lo(prior);mset(required,col?k:a,col?a:k);}
   required.r[a]|=needs.r[a];required.c[a]|=needs.c[a];
  }
  // The preceding loop may skip empty lines in the opposite coordinate.
  for(int a=0;a<25;a++){required.r[a]|=needs.r[a];required.c[a]|=needs.c[a];}
 }
 return true;
}
void availability(const Board &s,Row (&g)[7],bool outer){
 int n=s.n;U all=low(n);
 for(int j=0;j<n;j++)g[0][j]=all&~low(j+1);
 for(int t=1;t<=6;t++){
  U seen=0;
  for(int h=0;h<n;h++){
   int a=(!outer&&!(t%2))?n-1-h:h;
   U mask=g[0][a],v=s.b[a]&g[t-1][a];
   bool column=outer?bool(t%2):!(t%2);
   if(column){g[t][a]=seen&mask;seen|=v;}
   else if(!v)g[t][a]=0;
   else g[t][a]=mask&(outer?low(hi(v)):~low(lo(v)+1));
  }
 }
}
bool close(Board &s,bool exactPeel){
 int n=s.n;U all=low(n);
 for(;;){
  bool ch=false;
  int excess=0;
  for(int a=0;a<n;a++){
   if((s.b[a]&s.r[a])||(s.out[a]&s.in[a])||pop(s.r[a])>14)return false;
   excess+=max(0,pop(s.b[a])-10);
  }
  if(excess>8)return false;
  for(int a=0;a<n;a++){
   if(pop(s.r[a])==14)ch|=put(s.b,a,all&~s.r[a]);
   if(excess==8&&pop(s.b[a])>=10)ch|=put(s.r,a,all&~s.b[a]);
  }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
   U inside=low(b)&~low(a+1),outside=all&~(inside|bit(a)|bit(b));
   U common=s.r[a]&s.r[b];
   if(common&inside)ch|=dir(s,b,a);
   if(common&outside)ch|=dir(s,a,b);
   if(s.out[a]&s.in[a]&bit(b))return false;
   U free=((s.out[a]&bit(b))?inside:0)|((s.in[a]&bit(b))?outside:0);
   ch|=put(s.b,a,s.r[b]&free);ch|=put(s.b,b,s.r[a]&free);
  }
  for(int a=0;a<n;a++){
   U O=s.r[a]&s.out[a],I=s.r[a]&s.in[a];
   int no=pop(O),ni=pop(I);if(max(no,ni)>7)return false;
   for(U u=O;u;u&=u-1)ch|=put(s.b,lo(u),O);
   for(U u=I;u;u&=u-1)ch|=put(s.b,lo(u),I);
   for(U u=all&~(O|I|s.b[a]|bit(a));u;u&=u-1){
    int j=lo(u);
    bool o=no<7&&!(s.in[a]&bit(j))&&!(O&s.r[j]);
    bool i=ni<7&&!(s.out[a]&bit(j))&&!(I&s.r[j]);
    if(!o&&!i)ch|=put(s.b,a,bit(j));
    else if(s.r[a]&bit(j)){
     if(!o)ch|=dir(s,j,a);
     if(!i)ch|=dir(s,a,j);
    }
   }
  }
  Row O[7]{},I[7]{};availability(s,O,true);availability(s,I,false);
  for(int a=0;a<n;a++){
   U red=0;for(int t=0;t<=6;t++)red|=O[t][a]&I[6-t][a];
   if(red&s.b[a])return false;
   ch|=put(s.r,a,red);
  }
  if(ch)continue;
  if(n==25&&exactPeel){
   Mat host,need;
   for(int a=0;a<25;a++)for(U u=all&~(s.r[a]|low(a+1));u;u&=u-1)mset(host,a,lo(u));
   if(!peel(host,0,0,need))return false;
   for(int a=0;a<25;a++)ch|=put(s.b,a,need.r[a]);
  }
  if(!ch)return true;
 }
}
Board insert(const Board &s,int k,int &pos){
 Board t;t.n=s.n+1;
 pos=upper_bound(s.key,s.key+s.n,k)-s.key;
 for(int a=0;a<t.n;a++)t.key[a]=a==pos?k:s.key[a-(a>pos)];
 auto lift=[&](const Row &x,Row &y){
  U mask=low(pos);
  for(int a=0;a<s.n;a++)y[a+(a>=pos)]=(x[a]&mask)|((x[a]&~mask)<<1);
 };
 lift(s.r,t.r);lift(s.b,t.b);lift(s.in,t.in);lift(s.out,t.out);
 return t;
}
struct Common{Row b,r;};
map<U,Common> rows;
int v,cut,word;long long nodes,leaves,passes;bool done=true;
auto start=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void dfs(const Board &s,int last,int right,int left){
 if(!done)return;
 if((++nodes%4096)==0&&secs()>157){done=false;return;}
 if(!right&&!left){
  leaves++;
  Board q=s;
  if(!close(q,true))return;
  passes++;
  U m=q.b[v];if(pop(m)!=10)abort();
  auto p=rows.emplace(m,Common{q.b,q.r});
  if(!p.second)for(int a=0;a<25;a++){
   p.first->second.b[a]&=q.b[a];p.first->second.r[a]&=q.r[a];
  }
  return;
 }
 for(int code=last;code<30;code++){
  int k=code/2;bool rt=!(code%2);
  if(rt?(!right||k>cut):(!left||k<cut))continue;
  if(!rt&&right)continue;
  int where=0;
  Board q=insert(s,(rt?128:0)+2*k,where);
  int pivot=lower_bound(q.key,q.key+q.n,64)-q.key;
  put(q.b,pivot,bit(where));
  for(int mode=0;mode<2;mode++){
   Board child=q;
   dir(child,mode?where:pivot,mode?pivot:where);
   if(close(child,false))dfs(child,code,right-rt,left-!rt);
  }
 }
}
int main(int argc,char **argv){
 FILE *f=fopen(argv[1],"wb");if(!f)return 1;
 int pivots[]={0,24,1,23,2,22,3,21,4,20,5,19,6,18,7,17,8,16,9,15,10,14,11,13,12};
 for(int pv:pivots){
  v=pv;nodes=leaves=passes=0;rows.clear();
  for(word=0;word<16384&&done;word++){
   if(pop(word)!=7)continue;
   bool ballot=true;for(int i=1;i<=14;i++)if(2*pop(word&low(i))<i)ballot=false;
   if(!ballot)continue;
   for(cut=max(0,14-v);cut<=min(14,24-v)&&done;cut++){
    int right=24-v-cut,left=10-right;
    Board s;s.n=15;int j=0;
    for(int a=cut;a<14;a++)s.key[j++]=2*a+1;
    int pivot=j;s.key[j++]=64;
    for(int a=0;a<cut;a++)s.key[j++]=129+2*a;
    for(int a=0;a<15;a++)if(a!=pivot){
     int k=(s.key[a]%128)/2;
     put(s.r,a,bit(pivot));dir(s,word&bit(k)?pivot:a,word&bit(k)?a:pivot);
    }
    if(close(s,false))dfs(s,0,right,left);
   }
  }
  printf("pivot %d complete %d prefix-nodes %lld full-before-peel %lld after-peel %lld distinct-rows %zu elapsed %.1f\n",
         v+1,done,nodes,leaves,passes,rows.size(),secs());fflush(stdout);
  if(!done)break;
  U head[2]={(U)v,(U)rows.size()};fwrite(head,4,2,f);
  for(auto &p:rows){fwrite(&p.first,4,1,f);fwrite(p.second.b.data(),4,25,f);fwrite(p.second.r.data(),4,25,f);}
  fflush(f);
 }
 fclose(f);
}
'''

class SAT:
    def __init__(self):
        self.nv=1; self.C=[[1]]; self.g={}
        self.B={e:self.new() for e in combinations(range(25),2)}
        self.lines={}
        for op in "TRLB":
            g={}
            for e in sorted(self.B,reverse=op in "RB"):
                g.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(g.values())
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
        return [1]+[self.OR(h[i],self.AND(x,h[i-1])) for i in range(1,len(h))]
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
    def build(self,rows):
        B=lambda a,b:self.B[min(a,b),max(a,b)]
        for a,b,c,d in combinations(range(25),4):self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        P=self.B
        for op in "TRTRTR":P=self.step(P,op,True)[0]
        for x in P.values():self.c(-x)
        def rec(S,o,i):
            if o+i==6:
                for x in S.values():self.c(-x)
                return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit=self.step(S,op);assert len(hit)==24-o-i
                for z in hit:self.c(z)
                rec(child,p,q)
        rec(self.B,0,0)
        ex=[]
        for v in range(25):
            X=[B(v,j) if j!=v else -1 for j in range(25)]
            h=[1]+[-1]*19
            for x in X:h=self.advance(h,x)
            self.c(h[10]);self.c(-h[19]);ex.extend(h[11:19])
            if v not in rows:continue
            local=rows[v]
            if len(local)<=1500:
                guards=[]
                for mask,fb,fr in local:
                    s=self.new();guards.append(s);self.c(-s,-h[11])
                    for (a,b),z in self.B.items():
                        if fb[a]>>b&1:self.c(-s,z)
                        if fr[a]>>b&1:self.c(-s,-z)
                self.c(h[11],*guards)
            else:
                @lru_cache(None)
                def trie(k,ws):
                    if not ws:return -1
                    if k==25:return 1
                    a=trie(k+1,tuple(w>>1 for w in ws if not w&1))
                    b=trie(k+1,tuple(w>>1 for w in ws if w&1))
                    return a if a==b else self.OR(self.AND(-X[k],a),self.AND(X[k],b))
                self.c(h[11],trie(0,tuple(w for w,_,_ in local)));trie.cache_clear()
        h=[1]+[-1]*9
        for z in ex:h=self.advance(h,z)
        self.c(h[8]);self.c(-h[9])

t0=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td);src=p/"projection.cpp";exe=p/"project";out=p/"domains"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe),str(out)],check=True,timeout=186)
    data=out.read_bytes()
rows={};pos=0
while pos<len(data):
    v,n=struct.unpack_from("=II",data,pos);pos+=8
    rows[v]=[]
    for _ in range(n):
        rec=struct.unpack_from("=51I",data,pos);pos+=204
        rows[v].append((rec[0],rec[1:26],rec[26:]))
assert pos==len(data)
print("completed pivot tables",len(rows),"sha256",hashlib.sha256(data).hexdigest(),flush=True)
f=SAT();f.build(rows)
digest=hashlib.sha256()
for c in f.C:digest.update((" ".join(map(str,c))+" 0\n").encode())
print("m=129 variables",f.nv,"clauses",len(f.C),"base",digest.hexdigest(),flush=True)
with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
    timer=threading.Timer(max(2,246-(time.monotonic()-t0)),s.interrupt);timer.start()
    try:ans=s.solve_limited(expect_interrupt=True)
    finally:timer.cancel();timer.join()
    print("m=129 result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
    if ans:
        model=set(s.get_model());blue={e for e,x in f.B.items() if x in model}
        bits="".join("0" if e in blue else "1" for e in f.B)
        red=sum(not any(x in blue for x in ((a,b),(b,c),(c,d),(a,d))) for a,b,c,d in combinations(range(25),4))
        paths=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))) for a,b,c,d,e,f,g,h in combinations(range(25),8))
        print("lex red=1, 300 bits MSB-first",f"{int(bits,2):075x}","exact recount",len(blue),red,"/12650",paths,"/1081575",flush=True)
        assert (len(blue),red,paths)==(129,0,0)
    proof=(s.get_proof() or []) if ans is False else None
if proof is not None:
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
    print("CHECKED m=129 SAT-base contradiction; additions",used,"proof SHA256",
          hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)
```
