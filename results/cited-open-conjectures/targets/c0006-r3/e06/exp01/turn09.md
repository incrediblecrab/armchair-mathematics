```python
from pathlib import Path
from itertools import combinations
import hashlib, struct, tempfile, subprocess, shutil, time
from pysat.solvers import Minisat22, Glucose4

# Branch on whole tight-pivot rows, not individual edges. Record a nogood
# for each closed search node; replay the nogoods as RUP against a CNF.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t; using Row=array<U,25>;
int pop(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
int hi(U x){return 31-__builtin_clz(x);}
U bit(int i){return 1u<<i;}
U low(int k){return bit(k)-1;}
struct Board{int n=0,key[25]{};Row r{},b{},out{},in{};};
bool put(Row &s,int i,U x){
 x&=~(s[i]|bit(i));if(!x)return false;
 s[i]|=x;for(;x;x&=x-1)s[lo(x)]|=bit(i);return true;
}
bool dir(Board &s,int i,int j){
 if(s.out[i]&bit(j))return false;
 s.out[i]|=bit(j);s.in[j]|=bit(i);return true;
}
struct Mat{Row r{},c{};};
void mset(Mat &m,int i,int j){m.r[i]|=bit(j);m.c[j]|=bit(i);}
bool peel(const Mat &s,int o,int i,Mat &required){
 if(o+i==6)return true;
 for(int end=0;end<2;end++){
  bool col=end?bool(i%2):!(o%2),high=end?bool(i%2):bool(o%2);
  Mat t=s,needs;int hits=0;
  for(int a=0;a<25;a++){
   U h=col?s.c[a]:s.r[a];if(!h)continue;hits++;
   int b=high?hi(h):lo(h),x=col?b:a,y=col?a:b;
   t.r[x]&=~bit(y);t.c[y]&=~bit(x);
   if(!(h&(h-1)))mset(required,x,y);
  }
  if(hits!=24-o-i||!peel(t,o+!end,i+end,needs))return false;
  for(int a=0;a<25;a++){
   U u=col?needs.c[a]:needs.r[a];if(!u)continue;
   int b=high?hi(u):lo(u);
   U prior=(col?s.c[a]:s.r[a])&(high?~low(b+1):low(b));
   if(!prior)return false;
   if(!(prior&(prior-1))){int k=lo(prior);mset(required,col?k:a,col?a:k);}
  }
  for(int a=0;a<25;a++){required.r[a]|=needs.r[a];required.c[a]|=needs.c[a];}
 }
 return true;
}
void availability(const Board &s,Row (&g)[7],bool outer){
 int n=s.n;for(int a=0;a<n;a++)g[0][a]=low(n)&~low(a+1);
 for(int t=1;t<=6;t++){
  U seen=0;
  for(int h=0;h<n;h++){
   int a=(!outer&&!(t%2))?n-1-h:h;
   U mask=g[0][a],v=s.b[a]&g[t-1][a];
   if(outer?bool(t%2):!(t%2)){g[t][a]=seen&mask;seen|=v;}
   else if(!v)g[t][a]=0;
   else g[t][a]=mask&(outer?low(hi(v)):~low(lo(v)+1));
  }
 }
}
bool close(Board &s,bool exact){
 int n=s.n;U all=low(n);
 for(;;){
  bool ch=false;int ex=0;
  for(int a=0;a<n;a++){
   if((s.b[a]&s.r[a])||(s.out[a]&s.in[a])||pop(s.r[a])>14)return false;
   ex+=max(0,pop(s.b[a])-10);
  }
  if(ex>8)return false;
  for(int a=0;a<n;a++){
   if(pop(s.r[a])==14)ch|=put(s.b,a,all&~s.r[a]);
   if(ex==8&&pop(s.b[a])>=10)ch|=put(s.r,a,all&~s.b[a]);
  }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
   U mid=low(b)&~low(a+1),ext=all&~(mid|bit(a)|bit(b)),com=s.r[a]&s.r[b];
   if(com&mid)ch|=dir(s,b,a);
   if(com&ext)ch|=dir(s,a,b);
   if(s.out[a]&s.in[a]&bit(b))return false;
   U free=((s.out[a]&bit(b))?mid:0)|((s.in[a]&bit(b))?ext:0);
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
    if(!o&&!i)ch|=put(s.b,a,bit(j));else if(s.r[a]&bit(j)){
     if(!o)ch|=dir(s,j,a);if(!i)ch|=dir(s,a,j);
    }
   }
  }
  Row O[7]{},I[7]{};availability(s,O,true);availability(s,I,false);
  for(int a=0;a<n;a++){
   U rr=0;for(int t=0;t<=6;t++)rr|=O[t][a]&I[6-t][a];
   if(rr&s.b[a])return false;ch|=put(s.r,a,rr);
  }
  if(ch)continue;
  if(n==25&&exact){
   Mat host,need;
   for(int a=0;a<25;a++)for(U u=all&~(s.r[a]|low(a+1));u;u&=u-1)mset(host,a,lo(u));
   if(!peel(host,0,0,need))return false;
   for(int a=0;a<25;a++)ch|=put(s.b,a,need.r[a]);
  }
  if(!ch)return true;
 }
}
Board insert(const Board &s,int k,int &pos){
 Board t;t.n=s.n+1;pos=upper_bound(s.key,s.key+s.n,k)-s.key;
 for(int a=0;a<t.n;a++)t.key[a]=a==pos?k:s.key[a-(a>pos)];
 auto lift=[&](const Row &x,Row &y){
  U mask=low(pos);for(int a=0;a<s.n;a++)y[a+(a>=pos)]=(x[a]&mask)|((x[a]&~mask)<<1);
 };
 lift(s.r,t.r);lift(s.b,t.b);lift(s.in,t.in);lift(s.out,t.out);return t;
}
struct Facts{Row b{},r{};};
struct Item{Facts f;int id;};
map<U,Facts> tab;
vector<Item> opts[25];int v,cut,word;
void gen(const Board &s,int last,int right,int left){
 if(!right&&!left){
  Board q=s;if(!close(q,true))return;
  U m=q.b[v];if(pop(m)!=10)abort();
  auto p=tab.emplace(m,Facts{q.b,q.r});
  if(!p.second)for(int a=0;a<25;a++){
   p.first->second.b[a]&=q.b[a];p.first->second.r[a]&=q.r[a];
  }
  return;
 }
 for(int code=last;code<30;code++){
  int k=code/2;bool rt=!(code%2);
  if(rt?(!right||k>cut):(!left||k<cut))continue;
  if(!rt&&right)continue;
  int j;Board q=insert(s,(rt?128:0)+2*k,j);
  int p=lower_bound(q.key,q.key+q.n,64)-q.key;
  put(q.b,p,bit(j));
  for(int mode=0;mode<2;mode++){
   Board child=q;dir(child,mode?j:p,mode?p:j);
   if(close(child,false))gen(child,code,right-rt,left-!rt);
  }
 }
}
using T=chrono::steady_clock;auto start=T::now();
double secs(){return chrono::duration<double>(T::now()-start).count();}
FILE *pr;vector<U> decisions;long long nodes=0,clauses=0,open=0;bool stop=false;
void record(){
 U k=decisions.size();fwrite(&k,4,1,pr);fwrite(decisions.data(),4,k,pr);clauses++;
}
bool clash(const Facts &a,const Facts &b){
 for(int i=0;i<25;i++)if((a.b[i]&b.r[i])|(a.r[i]&b.b[i]))return true;
 return false;
}
bool search(const Facts &s,U fixed,U loose,int forced=-1){
 if(stop)return false;
 if((++nodes%512)==0 && (secs()>143||clauses>200000)){stop=true;return false;}
 int sum=0;int e[25];
 for(int i=0;i<25;i++){
  if((s.b[i]&s.r[i])||pop(s.r[i])>14){record();return true;}
  sum+=(e[i]=max(int(bool(loose&bit(i))),max(0,pop(s.b[i])-10)));
 }
 if(sum>8){record();return true;}
 int best=-1;vector<int> choices;
 for(int w=0;w<25;w++){
  if((fixed|loose)&bit(w))continue;
  if(e[w])continue;
  vector<int> ok;
  for(int j=0;j<(int)opts[w].size();j++){
   auto &t=opts[w][j].f;
   if((s.b[w]&t.r[w])||(s.r[w]&t.b[w]))continue;
   if(!clash(s,t))ok.push_back(j);
   if(best>=0 && ok.size()>choices.size() && w!=forced)break;
  }
  if(ok.empty()){
   loose|=bit(w);if(++sum>8){record();return true;}continue;
  }
  if(best<0||ok.size()<choices.size()||w==forced){
   best=w;choices.swap(ok);
   if(w==forced)break;
  }
 }
 if(best<0){
  // The domain relaxation may still admit a partial graph. Never count
  // such a node as a contradiction; leave it for the original SAT base.
  open++;return false;
 }
 bool done=true;
 for(int j:choices){
  auto &t=opts[best][j];Facts q=s;
  for(int i=0;i<25;i++){q.r[i]|=t.f.r[i];q.b[i]|=t.f.b[i];}
  decisions.push_back(t.id);
  if(!search(q,fixed|bit(best),loose))done=false;
  decisions.pop_back();if(stop)return false;
 }
 if(forced==0 && !fixed && !decisions.size()){
  fprintf(stdout,"pivot 1, all tight-row branches visited: closed %d, nodes %lld, open %lld, clauses %lld, seconds %.1f\n",
          done,nodes,open,clauses,secs());fflush(stdout);
  if(done){
   // Positive loose[0] follows from its row disjunction and these blockers.
   U marker=0xffffffff;fwrite(&marker,4,1,pr);fflush(pr);
  }
 }
 decisions.push_back(302+best);
 if(!search(s,fixed,loose|bit(best)))done=false;
 decisions.pop_back();
 if(done)record();return done;
}
int main(int argc,char **argv){
 FILE *out=fopen(argv[1],"wb");if(!out)return 1;
 int id=327;
 for(v=0;v<25;v++){
  tab.clear();
  for(word=0;word<16384;word++){
   if(pop(word)!=7)continue;bool ballot=true;
   for(int i=1;i<=14;i++)if(2*pop(word&low(i))<i)ballot=false;
   if(!ballot)continue;
   for(cut=max(0,14-v);cut<=min(14,24-v);cut++){
    int right=24-v-cut,left=10-right;
    Board s;s.n=15;int j=0;
    for(int a=cut;a<14;a++)s.key[j++]=2*a+1;
    int pivot=j;s.key[j++]=64;
    for(int a=0;a<cut;a++)s.key[j++]=129+2*a;
    for(int a=0;a<15;a++)if(a!=pivot){
     int k=(s.key[a]%128)/2;
     put(s.r,a,bit(pivot));dir(s,word&bit(k)?pivot:a,word&bit(k)?a:pivot);
    }
    if(close(s,false))gen(s,0,right,left);
   }
  }
  U sz=tab.size();fwrite(&sz,4,1,out);
  for(auto &p:tab){
   opts[v].push_back({p.second,id++});
   fwrite(&p.first,4,1,out);fwrite(p.second.b.data(),4,25,out);fwrite(p.second.r.data(),4,25,out);
  }
 }
 fclose(out);printf("pivot domains %d total rows, %.1f seconds\n",id-327,secs());fflush(stdout);
 pr=fopen(argv[2],"wb");if(!pr)return 2;
 bool closed=search(Facts{},0,0,0);
 fclose(pr);printf("cover complete=%d closed=%d nodes=%lld open=%lld nogoods=%lld seconds=%.1f\n",!stop,closed,nodes,open,clauses,secs());
}
'''

class Gates:
    def __init__(self,n,solver):
        self.n=n;self.s=solver;self.cache={};self.num=0
        self.sha=hashlib.sha256()
    def clause(self,*l):
        if 1 in l:return
        c=[x for x in l if x!=-1]
        self.s.add_clause(c)
        self.sha.update((" ".join(map(str,c))+" 0\n").encode());self.num+=1
    def new(self):
        self.n+=1;return self.n
    def both(self,a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1 or a==b:return b
        if b==1:return a
        k=(min(a,b),max(a,b))
        if k not in self.cache:
            z=self.cache[k]=self.new()
            self.clause(-z,a);self.clause(-z,b);self.clause(z,-a,-b)
        return self.cache[k]
    def either(self,a,b):return -self.both(-a,-b)
    def count(self,X,k):
        h=[1]+[-1]*k
        for x in X:
            h=[1]+[self.either(h[i],self.both(x,h[i-1])) for i in range(1,k+1)]
        return h

def certify(rows,trace,deadline):
    ids={e:k for k,e in enumerate(combinations(range(25),2),2)}
    B=lambda a,b:ids[min(a,b),max(a,b)]
    s=Minisat22()
    s.add_clause([1])
    g=Gates(326+sum(map(len,rows)),s)
    ex=[]
    for v in range(25):
        X=[B(v,j) for j in range(25) if j!=v]
        h=g.count(X,19)
        g.clause(h[10]);g.clause(-h[19])
        g.clause(-(302+v),h[11]);g.clause(302+v,-h[11])
        ex.extend(h[11:19])
        g.clause(-g.count([-x for x in X],15)[15])
    h=g.count(ex,9);g.clause(h[8]);g.clause(-h[9])
    for a,b,c,d in combinations(range(25),4):
        g.clause(B(a,b),B(b,c),B(c,d),B(a,d))
    lines={}
    for op in "TRLB":
        gr={}
        for e in sorted(ids,reverse=op in "RB"):
            gr.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
        lines[op]=list(gr.values())
    def step(S,op,dp=False):
        child={};hit=[]
        for row in lines[op]:
            h=-1
            for e in row:
                x=S.get(e,-1);z=g.both(ids[e] if dp else x,h)
                if z!=-1:child[e]=z
                h=g.either(h,x)
            if h!=-1:hit.append(h)
        return child,hit
    P=ids
    for op in "TRTRTR":P=step(P,op,True)[0]
    for x in P.values():g.clause(-x)
    def rec(S,o,i):
        if o+i==6:
            for z in S.values():g.clause(-z)
            return
        for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
            child,hit=step(S,op);assert len(hit)==24-o-i
            for z in hit:g.clause(z)
            rec(child,p,q)
    rec(ids,0,0)
    # Share consequences up a balanced tree: an individual selector
    # still propagates every one of its board's fixed colours.
    nextid=327
    for v,rs in enumerate(rows):
        leaves=[]
        for mask,b,r in rs:
            fb=sum(1<<j for j,(a,w) in enumerate(ids) if b[a]>>w&1)
            fr=sum(1<<j for j,(a,w) in enumerate(ids) if r[a]>>w&1)
            assert not fb&fr and mask==b[v] and mask.bit_count()==10
            leaves.append((nextid,fb,fr,None));nextid+=1
        def tree(lo,hi):
            if hi-lo==1:return leaves[lo]
            mid=(lo+hi)//2
            a=tree(lo,mid);b=tree(mid,hi);z=g.new()
            g.clause(-a[0],z);g.clause(-b[0],z);g.clause(-z,a[0],b[0])
            return z,a[1]&b[1],a[2]&b[2],(a,b)
        def imply(t,pb,pr):
            z,fb,fr,kids=t
            for sign,x in ((1,fb&~pb),(-1,fr&~pr)):
                while x:
                    bit=x&-x;x-=bit
                    g.clause(-z,sign*(bit.bit_length()+1))
            if kids:
                for t in kids:imply(t,fb,fr)
        root=tree(0,len(leaves))
        g.clause(302+v,root[0]);imply(root,0,0)
    print("m=129 independent replay base (unit 1 followed by hashed clauses)",
          g.n,g.num+1,g.sha.hexdigest(),flush=True)
    pos=used=0;proved_first=proved_all=False
    while pos<len(trace):
        if not used%256 and time.monotonic()>deadline:break
        k=struct.unpack_from("=I",trace,pos)[0];pos+=4
        if k==0xffffffff:
            c=[302]
        else:
            c=[-x for x in struct.unpack_from(f"={k}I",trace,pos)];pos+=4*k
        ok,_=s.propagate(assumptions=[-x for x in c])
        if ok:
            print("stopped at non-RUP nogood",used+1,c,"no further exclusion",flush=True);break
        used+=1
        if c==[302]:
            proved_first=True
            print("PROOF-CHECKED m=129 impossible with vertex 1 tight; RUP additions",used,flush=True)
        if not c or not s.add_clause(c,no_return=False):
            proved_all=True
            print("PROOF-CHECKED m=129 unrestricted contradiction; RUP additions",used,flush=True)
            break
    print("replay",used,"checked; consumed bytes",pos,"of",len(trace),
          "tight-first exclusion",proved_first,"unrestricted exclusion",proved_all,flush=True)
    s.delete()

start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td);src=p/"cover.cpp";exe=p/"cover";dom=p/"rows";nog=p/"proof"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe),str(dom),str(nog)],check=True,timeout=170)
    data=dom.read_bytes();trace=nog.read_bytes()
rows=[];pos=0;chunks={}
for v in range(25):
    begin=pos
    n=struct.unpack_from("=I",data,pos)[0];pos+=4
    rs=[]
    for _ in range(n):
        r=struct.unpack_from("=51I",data,pos);pos+=204
        rs.append((r[0],r[1:26],r[26:]))
    rows.append(rs);chunks[v]=struct.pack("=I",v)+data[begin:pos]
assert pos==len(data)
old_order=[0,24,1,23,2,22,3,21,4,20,5,19,6,18,7,17,8,16,9,15,10,14,11,13,12]
assert hashlib.sha256(b"".join(chunks[v] for v in old_order)).hexdigest()=="1f1e0957ca3811be4326b4a84cf90d58018dc74e016b8ef966dff63f3ed97425"
print("matched turn-8 tables; nogood stream SHA256",hashlib.sha256(trace).hexdigest(),flush=True)
del chunks,data
certify(rows,trace,start+285)
```
