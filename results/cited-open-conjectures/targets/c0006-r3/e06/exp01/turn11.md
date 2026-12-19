```python
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, shutil, struct, hashlib, time
from pysat.solvers import Glucose4, Minisat22

# Split on complete pivot boards. The SAT solver gets the board facts as
# assumptions, not as thousands of mutually competing selector variables.
# Every blocked board must independently unit-propagate to contradiction
# after replaying only verified RUP additions.
start = time.monotonic()
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint32_t;using R=array<U,25>;
U bit(int a){return 1u<<a;} U low(int a){return bit(a)-1;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);} int hi(U x){return 31-__builtin_clz(x);}
struct B{int n=0,key[25]{};R r{},b{},o{},i{};};
bool put(R &s,int a,U x){
 x&=~(s[a]|bit(a));if(!x)return false;
 s[a]|=x;for(;x;x&=x-1)s[lo(x)]|=bit(a);return true;
}
bool dir(B &s,int a,int b){
 if(s.o[a]&bit(b))return false;
 s.o[a]|=bit(b);s.i[b]|=bit(a);return true;
}
struct Mat{R r{},c{};};
void setm(Mat &m,int a,int b){m.r[a]|=bit(b);m.c[b]|=bit(a);}
bool peel(const Mat &s,int o,int i,Mat &need){
 if(o+i==6)return true;
 for(int end=0;end<2;end++){
  bool col=end?bool(i%2):!(o%2), high=end?bool(i%2):bool(o%2);
  Mat t=s,z;int hits=0;
  for(int a=0;a<25;a++){
   U h=col?s.c[a]:s.r[a];if(!h)continue;hits++;
   int b=high?hi(h):lo(h),x=col?b:a,y=col?a:b;
   t.r[x]&=~bit(y);t.c[y]&=~bit(x);
   if(pc(h)==1)setm(need,x,y);
  }
  if(hits!=24-o-i||!peel(t,o+!end,i+end,z))return false;
  for(int a=0;a<25;a++){
   U u=col?z.c[a]:z.r[a];if(!u)continue;
   int b=high?hi(u):lo(u);
   U h=(col?s.c[a]:s.r[a])&(high?~low(b+1):low(b));
   if(!h)return false;
   if(pc(h)==1){int k=lo(h);setm(need,col?k:a,col?a:k);}
  }
  for(int a=0;a<25;a++){need.r[a]|=z.r[a];need.c[a]|=z.c[a];}
 }
 return true;
}
void paths(const B &s,R (&g)[7],bool outer){
 int n=s.n;for(int a=0;a<n;a++)g[0][a]=low(n)&~low(a+1);
 for(int j=1;j<=6;j++){
  U seen=0;
  for(int h=0;h<n;h++){
   int a=!outer&&!(j%2)?n-1-h:h;U mask=g[0][a],v=s.b[a]&g[j-1][a];
   if(outer?bool(j%2):!(j%2)){g[j][a]=seen&mask;seen|=v;}
   else g[j][a]=!v?0:mask&(outer?low(hi(v)):~low(lo(v)+1));
  }
 }
}
bool close(B &s,bool exact){
 int n=s.n;U all=low(n);
 for(;;){
  bool ch=false;int ex=0;
  for(int a=0;a<n;a++){
   if((s.b[a]&s.r[a])||(s.o[a]&s.i[a])||pc(s.r[a])>14)return false;
   ex+=max(0,pc(s.b[a])-10);
  }
  if(ex>8)return false;
  for(int a=0;a<n;a++){
   if(pc(s.r[a])==14)ch|=put(s.b,a,all&~s.r[a]);
   if(ex==8&&pc(s.b[a])>=10)ch|=put(s.r,a,all&~s.b[a]);
  }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
   U mid=low(b)&~low(a+1),ext=all&~(mid|bit(a)|bit(b)),com=s.r[a]&s.r[b];
   if(com&mid)ch|=dir(s,b,a);if(com&ext)ch|=dir(s,a,b);
   if(s.o[a]&s.i[a]&bit(b))return false;
   U arc=((s.o[a]&bit(b))?mid:0)|((s.i[a]&bit(b))?ext:0);
   ch|=put(s.b,a,s.r[b]&arc);ch|=put(s.b,b,s.r[a]&arc);
  }
  for(int a=0;a<n;a++){
   U O=s.r[a]&s.o[a],I=s.r[a]&s.i[a];
   int no=pc(O),ni=pc(I);if(max(no,ni)>7)return false;
   for(U u=O;u;u&=u-1)ch|=put(s.b,lo(u),O);
   for(U u=I;u;u&=u-1)ch|=put(s.b,lo(u),I);
   for(U u=all&~(O|I|s.b[a]|bit(a));u;u&=u-1){
    int j=lo(u);bool o=no<7&&!(s.i[a]&bit(j))&&!(O&s.r[j]);
    bool i=ni<7&&!(s.o[a]&bit(j))&&!(I&s.r[j]);
    if(!o&&!i)ch|=put(s.b,a,bit(j));else if(s.r[a]&bit(j)){
     if(!o)ch|=dir(s,j,a);if(!i)ch|=dir(s,a,j);
    }
   }
  }
  R O[7]{},I[7]{};paths(s,O,true);paths(s,I,false);
  for(int a=0;a<n;a++){
   U rr=0;for(int j=0;j<=6;j++)rr|=O[j][a]&I[6-j][a];
   if(rr&s.b[a])return false;ch|=put(s.r,a,rr);
  }
  if(ch)continue;
  if(n==25&&exact){
   Mat host,need;
   for(int a=0;a<25;a++)for(U u=all&~(s.r[a]|low(a+1));u;u&=u-1)setm(host,a,lo(u));
   if(!peel(host,0,0,need))return false;
   for(int a=0;a<25;a++)ch|=put(s.b,a,need.r[a]);
  }
  if(!ch)return true;
 }
}
B insert(const B &s,int k,int &pos){
 B t;t.n=s.n+1;pos=upper_bound(s.key,s.key+s.n,k)-s.key;
 for(int a=0;a<t.n;a++)t.key[a]=a==pos?k:s.key[a-(a>pos)];
 auto lift=[&](const R &x,R &y){U m=low(pos);
  for(int a=0;a<s.n;a++)y[a+(a>=pos)]=(x[a]&m)|((x[a]&~m)<<1);};
 lift(s.r,t.r);lift(s.b,t.b);lift(s.i,t.i);lift(s.o,t.o);return t;
}
int cut,v;FILE *f;U emitted;
void gen(const B &s,int last,int right,int left){
 if(!right&&!left){
  B q=s;if(!close(q,true))return;
  emitted++;
  for(const R *t:{&q.r,&q.b,&q.o})fwrite(t->data(),4,25,f);
  return;
 }
 for(int code=last;code<30;code++){
  int k=code/2;bool rt=!(code%2);
  if(rt?(!right||k>cut):(!left||k<cut))continue;
  if(!rt&&right)continue;
  int j;B q=insert(s,(rt?128:0)+2*k,j);
  int p=lower_bound(q.key,q.key+q.n,64)-q.key;put(q.b,p,bit(j));
  for(int m=0;m<2;m++){
   B z=q;dir(z,m?j:p,m?p:j);
   if(close(z,false))gen(z,code,right-rt,left-!rt);
  }
 }
}
int main(int argc,char **argv){
 f=fopen(argv[1],"wb");if(!f)return 1;
 int piv[]={0,11,12,24,1,13,14,2,15};
 for(int pv:piv){
  v=pv;emitted=0;long pos=ftell(f);fwrite(&emitted,4,1,f);
  for(int w=0;w<16384;w++){
   if(pc(w)!=7)continue;bool ballot=true;
   for(int j=1;j<=14;j++)if(2*pc(w&low(j))<j)ballot=false;
   if(!ballot)continue;
   for(cut=max(0,14-v);cut<=min(14,24-v);cut++){
    int right=24-v-cut,left=10-right;
    B s;s.n=15;int j=0;
    for(int a=cut;a<14;a++)s.key[j++]=2*a+1;
    int pivot=j;s.key[j++]=64;
    for(int a=0;a<cut;a++)s.key[j++]=129+2*a;
    for(int a=0;a<15;a++)if(a!=pivot){
     int k=(s.key[a]%128)/2;put(s.r,a,bit(pivot));
     dir(s,w&bit(k)?pivot:a,w&bit(k)?a:pivot);
    }
    if(close(s,false))gen(s,0,right,left);
   }
  }
  fseek(f,pos,SEEK_SET);fwrite(&emitted,4,1,f);fseek(f,0,SEEK_END);
 }
 fclose(f);
}
'''

class Gates:
    def __init__(self):
        self.n=1;self.C=[[1]];self.g={}
        self.B={e:self.new() for e in combinations(range(25),2)}
        self.F={e:self.new() for e in self.B}
    def new(self):self.n+=1;return self.n
    def c(self,*l):
        if 1 not in l:self.C.append([x for x in l if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1 or a==b:return b
        if b==1:return a
        k=(min(a,b),max(a,b))
        if k not in self.g:
            z=self.g[k]=self.new()
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.g[k]
    def OR(self,a,b):return -self.AND(-a,-b)
    def count(self,X,k):
        h=[1]+[-1]*k
        for x in X:h=[1]+[self.OR(h[i],self.AND(x,h[i-1])) for i in range(1,k+1)]
        return h
    def build(self):
        B=lambda i,j:self.B[min(i,j),max(i,j)]
        F=lambda i,j:self.F[i,j] if i<j else -self.F[j,i]
        for a,b,c,d in combinations(range(25),4):self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        lines={}
        for op in "TRLB":
            d={}
            for e in sorted(self.B,reverse=op in "RB"):
                d.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            lines[op]=list(d.values())
        def step(S,op,dp=False):
            child,hit,before={},{},{}
            for i,line in enumerate(lines[op]):
                h=-1
                for e in line:
                    x=S.get(e,-1);before[e]=h
                    z=self.AND(self.B[e] if dp else x,h)
                    if z!=-1:child[e]=z
                    h=self.OR(h,x)
                if h!=-1:hit[i]=h
            return child,hit,before
        all_dp=[]
        for ops in ("TRTRTR","LBLBLB"):
            P=self.B;levels=[dict.fromkeys(P,1)]
            for op in ops:
                P,_,before=step(P,op,True);levels.append(before)
            all_dp.append(levels)
        for e,x in self.B.items():
            for t in range(7):
                self.c(-x,-all_dp[0][t][e],-all_dp[1][6-t][e])
        def rec(S,o,i):
            if o+i==6:
                for z in S.values():self.c(-z)
                return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit,_=step(S,op);assert len(hit)==24-o-i
                for z in hit.values():self.c(z)
                rec(child,p,q)
        rec(self.B,0,0)
        ex=[];deficit=[[],[]];self.loose=[]
        for v in range(25):
            J=[(v+t)%25 for t in range(1,25)]
            for j in J:
                for k in J[:J.index(j)]:self.c(-F(v,j),B(v,k),B(j,k))
            for side in range(2):
                arcs=[self.AND(-B(v,j),F(j,v) if side else F(v,j)) for j in J]
                for a,b in combinations(range(24),2):
                    self.c(-arcs[a],-arcs[b],B(J[a],J[b]))
                h=self.count(arcs,8);self.c(-h[8])
                deficit[side].extend(-h[k] for k in range(1,8))
            h=self.count([B(v,j) for j in J],19)
            self.c(h[10]);self.c(-h[19]);self.loose.append(h[11]);ex.extend(h[11:19])
        for seq in deficit:
            h=self.count(seq,5);self.c(h[4]);self.c(-h[5])
        h=self.count(ex,9);self.c(h[8]);self.c(-h[9])

def digest(C):
    h=hashlib.sha256()
    for c in C:h.update((" ".join(map(str,c))+" 0\n").encode())
    return h.hexdigest()

def recount(f,model):
    blue={e for e,x in f.B.items() if x in model}
    bits=''.join('0' if e in blue else '1' for e in f.B)
    red=sum(not any(x in blue for x in ((a,b),(b,c),(c,d),(a,d))) for a,b,c,d in combinations(range(25),4))
    ap=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))) for a,b,c,d,e,f,g,h in combinations(range(25),8))
    print("lex red=1, 300 bits MSB-first",f"{int(bits,2):075x}",len(blue),red,"/12650",ap,"/1081575",flush=True)
    assert (len(blue),red,ap)==(129,0,0)

def test(f,v,raw,prior,deadline):
    base=f.C+[[-f.loose[v]]]+[[f.loose[j]] for j in prior]
    n=len(raw)//300
    print("pivot",v+1,"boards",n,"base",digest(base),"board hash",hashlib.sha256(raw).hexdigest(),flush=True)
    accepted=learned=skipped=offset=0
    untouched={}; known=set()
    stats=hashlib.sha256()
    edgeinfo=[(a,b,1<<a,1<<b,f.B[a,b],f.F[a,b]) for a,b in f.B]
    with Glucose4(bootstrap_with=base,with_proof=True) as sol, Minisat22(bootstrap_with=base) as ck:
        for i,rec in enumerate(struct.iter_unpack("=75I",raw)):
            mask=rec[25+v]
            untouched[mask]=untouched.get(mask,0)+1
        for i,rec in enumerate(struct.iter_unpack("=75I",raw)):
            if time.monotonic()>deadline:break
            r,b,o=rec[:25],rec[25:50],rec[50:]
            facts=[]
            for a,j,ba,bj,x,y in edgeinfo:
                if r[a]&bj:facts.append(-x)
                if b[a]&bj:facts.append(x)
                if o[a]&bj:facts.append(y)
                if o[j]&ba:facts.append(-y)
            mask=b[v]
            ok,_=ck.propagate(assumptions=facts)
            if ok:
                sol.conf_budget(3000)
                ans=sol.solve_limited(assumptions=facts)
                if ans is True:
                    recount(f,set(sol.get_model()));return "model"
                core=sol.get_core() if ans is False else None
                # Learned clauses are usable globally only if they pass
                # independent RUP without *any* board assumptions.
                pf=sol.prfile
                pf.seek(offset)
                for line in pf:
                    if line[:1]==b'd':continue
                    ls=list(map(int,line.split()))
                    if not ls or ls[-1]!=0:raise ValueError("invalid proof record")
                    c=ls[:-1]
                    if not c:continue
                    valid,_=ck.propagate(assumptions=[-x for x in c])
                    if valid:
                        skipped+=1
                        continue
                    ck.add_clause(c);learned+=1
                    stats.update((" ".join(map(str,c))+" 0\n").encode())
                offset=pf.tell()
                if core:
                    valid,_=ck.propagate(assumptions=core)
                    if not valid:
                        c=tuple(-x for x in core)
                        if c not in known:
                            known.add(c);ck.add_clause(c);sol.add_clause(c)
                            stats.update((" ".join(map(str,c))+" 0\n").encode())
                ok,_=ck.propagate(assumptions=facts)
            if not ok:
                accepted+=1;untouched[mask]-=1
                stats.update(struct.pack("=I",i))
            if (i+1)%1000==0:
                print("pivot",v+1,"visited",i+1,"certified boards",accepted,
                      "checked solver additions",learned,"seconds",round(time.monotonic()-start,1),flush=True)
    closed_masks=sorted(k for k,t in untouched.items() if not t)
    print("pivot",v+1,"checked impossible boards",accepted,"/",n,
          "entire blue-neighbour masks blocked",len(closed_masks),"/",len(untouched),
          "RUP learnts",learned,"RUP cores",len(known),"unused non-RUP lines",skipped,
          "transcript",stats.hexdigest(),flush=True)
    if accepted==n:
        print("CHECKED all alternatives: m=129 implies blue degree >10 at vertex",v+1,
              "given previously established loose vertices",[j+1 for j in prior],flush=True)
        return "excluded"
    print("first completely blocked masks, bit j = vertex j+1:",
          [f"{k:07x}" for k in closed_masks[:10]],flush=True)
    return "incomplete"

with tempfile.TemporaryDirectory() as td:
    p=Path(td);src=p/"local.cpp";exe=p/"local";out=p/"boards"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe),str(out)],check=True)
    data=out.read_bytes()
order=[0,11,12,24,1,13,14,2,15]
pos=0;parts={}
for v in order:
    k=struct.unpack_from("=I",data,pos)[0];pos+=4
    parts[v]=memoryview(data)[pos:pos+300*k];pos+=300*k
assert pos==len(data)
print("complete full-board counts",[len(parts[v])//300 for v in order],
      "seconds",round(time.monotonic()-start,1),flush=True)
f=Gates();f.build()
print("unrestricted m=129 base",f.n,len(f.C),digest(f.C),flush=True)
prior=[]
for v in order:
    if time.monotonic()>start+269:break
    ans=test(f,v,parts[v],prior,min(start+280,time.monotonic()+(115 if v==0 else 66)))
    if ans=="model":break
    if ans=="excluded":prior.append(v)
print("m=129 proved loose pivots",[v+1 for v in prior],"unrestricted exclusion",len(prior)>8,flush=True)
```
