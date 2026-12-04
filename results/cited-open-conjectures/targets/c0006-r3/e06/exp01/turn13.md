```python
from itertools import combinations
from functools import reduce
from operator import and_
from pathlib import Path
import hashlib, shutil, struct, subprocess, tempfile, time
from pysat.solvers import Glucose4, Minisat22

start=time.monotonic()
m=127
D=2*m-250
budget=129-m

def recount(n,blue):
    cycles=paths=nc=np=0
    for a,b,c,d in combinations(range(n),4):
        nc+=1
        cycles+=not any(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        np+=1
        paths+=all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
    return len(blue),cycles,nc,paths,np

witness="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits="".join(f"{int(x,16):04b}" for x in witness)
assert len(bits)==276
blue={e for e,x in zip(combinations(range(24),2),bits,strict=True) if x=="0"}
lower=recount(24,blue)
print("24-vertex lower certificate: blue, red MC4, 4-subsets, blue AP8, 8-subsets:",lower,flush=True)
assert lower==(121,0,10626,0,735471)

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint32_t;using R=array<U,25>;
U bit(int a){return 1u<<a;} U low(int a){return bit(a)-1;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);} int hi(U x){return 31-__builtin_clz(x);}
const int D=4,K=2;
int v,cut;U prior;FILE *f;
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
int peel(const Mat &s,int o,int i,int left,Mat &need){
 if(o+i==6)return 0;
 int worst=0;
 for(int end=0;end<2;end++){
  bool col=end?bool(i%2):!(o%2), high=end?bool(i%2):bool(o%2);
  Mat t=s,z;int hits=0;
  for(int a=0;a<25;a++){
   U h=col?s.c[a]:s.r[a];if(!h)continue;hits++;
   int b=high?hi(h):lo(h),x=col?b:a,y=col?a:b;
   t.r[x]&=~bit(y);t.c[y]&=~bit(x);
  }
  int miss=24-o-i-hits;
  if(miss>left)return left+1;
  int tail=peel(t,o+!end,i+end,left-miss,z);
  if(miss+tail>left)return left+1;
  worst=max(worst,miss+tail);
  for(int a=0;a<25;a++){
   U h=col?s.c[a]:s.r[a];
   if(miss+tail==left && h && !(h&(h-1))){
    int b=lo(h);setm(need,col?b:a,col?a:b);
   }
   U u=col?z.c[a]:z.r[a];if(!u)continue;
   int b=high?hi(u):lo(u);
   U support=h&(high?~low(b+1):low(b));
   if(!support)return left+1;
   if(!(support&(support-1))){int k=lo(support);setm(need,col?k:a,col?a:k);}
  }
  for(int a=0;a<25;a++){need.r[a]|=z.r[a];need.c[a]|=z.c[a];}
 }
 return worst;
}
void paths(int n,const R &s,R (&g)[7],bool outer){
 for(int a=0;a<n;a++)g[0][a]=low(n)&~low(a+1);
 for(int j=1;j<=6;j++){
  U seen=0;
  for(int h=0;h<n;h++){
   int a=!outer&&!(j%2)?n-1-h:h;U mask=g[0][a],w=s[a]&g[j-1][a];
   if(outer?bool(j%2):!(j%2)){g[j][a]=seen&mask;seen|=w;}
   else g[j][a]=!w?0:mask&(outer?low(hi(w)):~low(lo(w)+1));
  }
 }
}
bool close(B &s,bool exact){
 int n=s.n;U all=low(n);
 int pv=lower_bound(s.key,s.key+n,64)-s.key,nb[25],cap[25];
 for(int a=0;a<n;a++){
  int x=a<pv?a:(a==pv?v:a+v-pv);
  int y=a<pv?a+v-pv:(a==pv?v:a+25-n);
  U range=low(y+1)&~low(x);
  nb[a]=10+bool(prior&range);cap[a]=14-!(range&~prior);
 }
 for(;;){
  bool ch=false;int ex=pc(prior);
  for(int a=0;a<n;a++){
   if((s.b[a]&s.r[a])||(s.o[a]&s.i[a])||pc(s.r[a])>cap[a])return false;
   ex+=max(0,pc(s.b[a])-nb[a]);
  }
  if(ex>D)return false;
  for(int a=0;a<n;a++){
   if(pc(s.r[a])==cap[a])ch|=put(s.b,a,all&~s.r[a]);
   if(ex==D&&pc(s.b[a])>=nb[a])ch|=put(s.r,a,all&~s.b[a]);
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
  R O[7]{},I[7]{};paths(n,s.b,O,true);paths(n,s.b,I,false);
  for(int a=0;a<n;a++){
   U rr=0;for(int j=0;j<=6;j++)rr|=O[j][a]&I[6-j][a];
   if(rr&s.b[a])return false;ch|=put(s.r,a,rr);
  }
  if(ch)continue;
  if(n==25&&exact){
   Mat host,need;
   for(int a=0;a<25;a++)for(U u=all&~(s.r[a]|low(a+1));u;u&=u-1)setm(host,a,lo(u));
   if(peel(host,0,0,K,need)>K)return false;
   paths(n,host.r,O,true);paths(n,host.r,I,false);
   for(int a=0;a<25;a++){
    U supported=0;
    for(int j=0;j<=6;j++)supported|=O[j][a]&I[6-j][a];
    ch|=put(s.b,a,need.r[a]|(all&~(low(a+1)|supported)));
   }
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
void gen(const B &s,int last,int right,int left){
 if(!right&&!left){
  B q=s;if(!close(q,true))return;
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
 v=atoi(argv[1]);prior=atoi(argv[2]);
 if((prior&bit(v))||pc(prior)>D)return 2;
 f=fopen(argv[3],"wb");if(!f)return 1;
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
 return fclose(f)!=0;
}
'''

class Gates:
    def __init__(self):
        self.n=1;self.C=[[1]];self.g={}
        self.B={e:self.new() for e in combinations(range(25),2)}
        self.F={e:self.new() for e in self.B}
    def new(self):
        self.n+=1
        return self.n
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
    def advance(self,h,x):
        return [1]+[self.OR(h[i],self.AND(x,h[i-1])) for i in range(1,len(h))]
    def count(self,X,k):
        h=[1]+[-1]*k
        for x in X:h=self.advance(h,x)
        return h
    def build(self,v,prior):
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
            child,hit,before={},[],{}
            for line in lines[op]:
                h=-1
                for e in line:
                    x=S.get(e,-1);before[e]=h
                    z=self.AND(self.B[e] if dp else x,h)
                    if z!=-1:child[e]=z
                    h=self.OR(h,x)
                if h!=-1:hit.append(h)
            return child,hit,before
        levels=[]
        for ops in ("TRTRTR","LBLBLB"):
            P=self.B;lev=[dict.fromkeys(P,1)]
            for op in ops:
                P,_,before=step(P,op,True);lev.append(before)
            levels.append(lev)
        for e,x in self.B.items():
            support=[self.AND(levels[0][t][e],levels[1][6-t][e]) for t in range(7)]
            # With 128 and 129 excluded, a 127-edge avoiding graph is saturated.
            self.c(x,*support)
            for z in support:self.c(-x,-z)
        def rec(S,o,i,h):
            if o+i==6:
                for z in S.values():self.c(-z)
                self.c(h[-1]);return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit,_=step(S,op)
                assert len(hit)==24-o-i
                hh=h
                for z in hit:
                    self.c(z,-hh[-1])
                    hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.B,0,0,[1]+[-1]*budget)
        ex=[];deficit=[[],[]];rem=D-len(prior)
        for w in range(25):
            J=[(w+t)%25 for t in range(1,25)]
            for k,j in enumerate(J):
                for u in J[:k]:self.c(-F(w,j),B(w,u),B(j,u))
            for side in range(2):
                arcs=[self.AND(-B(w,j),F(j,w) if side else F(w,j)) for j in J]
                for a,b in combinations(range(24),2):self.c(-arcs[a],-arcs[b],B(J[a],J[b]))
                h=self.count(arcs,8);self.c(-h[8])
                deficit[side].extend(-h[k] for k in range(1,8))
            floor=10+(w in prior)
            h=self.count([B(w,j) for j in J],floor+rem+1)
            self.c(h[floor]);self.c(-h[-1])
            if w==v:self.c(-h[11])
            ex.extend(h[floor+1:floor+rem+1])
        for seq in deficit:
            h=self.count(seq,D//2+1);self.c(h[-2]);self.c(-h[-1])
        h=self.count(ex,rem+1);self.c(h[-2]);self.c(-h[-1])

def test(v,raw,prior,deadline):
    f=Gates();f.build(v,prior)
    groups={}
    for rec in struct.iter_unpack("=75I",raw):
        assert rec[25+v].bit_count()==10 and rec[v].bit_count()==14
        groups.setdefault(rec[25+v],[]).append(rec)
    n=len(raw)//300
    ch=hashlib.sha256()
    for c in f.C:ch.update((" ".join(map(str,c))+" 0\n").encode())
    print(m,"pivot",v+1,"prior",[p+1 for p in prior],"oriented boards",n,
          "masks",len(groups),"board SHA",hashlib.sha256(raw).hexdigest(),
          "base",f.n,len(f.C),ch.hexdigest(),flush=True)
    accepted=learned=skipped=offset=cores=0
    stats=hashlib.sha256()
    edgeinfo=[(a,b,1<<a,1<<b,f.B[a,b],f.F[a,b]) for a,b in f.B]
    def facts(rec):
        r,b,o=rec[:25],rec[25:50],rec[50:]
        A=[]
        for a,j,ba,bj,x,y in edgeinfo:
            if r[a]&bj:A.append(-x)
            if b[a]&bj:A.append(x)
            if o[a]&bj:A.append(y)
            if o[j]&ba:A.append(-y)
        return A
    with Glucose4(bootstrap_with=f.C,with_proof=True) as sol, Minisat22(bootstrap_with=f.C) as ck:
        def block(A,limit):
            nonlocal offset,learned,skipped,cores
            if not ck.propagate(assumptions=A)[0]:return True
            sol.conf_budget(limit)
            ans=sol.solve_limited(assumptions=A)
            if ans is True:
                positive=set(sol.get_model())
                blue={e for e,x in f.B.items() if x in positive}
                bits="".join("0" if e in blue else "1" for e in f.B)
                cert=recount(25,blue)
                print("candidate lex red=1, 300 bits MSB-first",f"{int(bits,2):075x}",
                      "independent certificate",cert,flush=True)
                assert cert==(m,0,12650,0,1081575)
                raise SystemExit(0)
            core=sol.get_core() if ans is False else None
            pf=sol.prfile;pf.seek(offset)
            for line in pf:
                if line[:1]==b'd':continue
                ls=list(map(int,line.split()))
                assert ls and ls[-1]==0
                c=ls[:-1]
                if not c:continue
                if ck.propagate(assumptions=[-x for x in c])[0]:
                    skipped+=1;continue
                ck.add_clause(c);learned+=1
                stats.update((" ".join(map(str,c))+" 0\n").encode())
            offset=pf.tell()
            if core and not ck.propagate(assumptions=core)[0]:
                c=[-x for x in core]
                ck.add_clause(c);sol.add_clause(c);cores+=1
                stats.update((" ".join(map(str,c))+" 0\n").encode())
                return True
            return not ck.propagate(assumptions=A)[0]
        for mask,rs in groups.items():
            if time.monotonic()>deadline:break
            closed=False
            if len(rs)>2:
                common=tuple(reduce(and_,col) for col in zip(*rs))
                closed=block(facts(common),125)
            if closed:
                accepted+=len(rs);stats.update(struct.pack("=II",mask,len(rs)))
            else:
                for rec in rs:
                    if time.monotonic()>deadline:break
                    if block(facts(rec),4500):
                        accepted+=1;stats.update(struct.pack("=75I",*rec))
    print(m,"pivot",v+1,"certified boards",accepted,"/",n,"RUP learnts",learned,
          "RUP cores",cores,"unused lines",skipped,"transcript",stats.hexdigest(),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    return accepted==n

with tempfile.TemporaryDirectory() as td:
    p=Path(td);src=p/"local.cpp";exe=p/"local";out=p/"boards"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    prior=[]
    for v in [12,11,13,14,10,15,9]:
        if time.monotonic()>start+270:break
        subprocess.run([str(exe),str(v),str(sum(1<<j for j in prior)),str(out)],check=True)
        if test(v,out.read_bytes(),prior,min(start+280,time.monotonic()+80)):
            prior.append(v)
        if len(prior)>D:break
    print("m=127 proved loose pivots",[v+1 for v in prior],"excess budget",D,
          "maximum-blue case excluded",len(prior)>D,flush=True)
```
