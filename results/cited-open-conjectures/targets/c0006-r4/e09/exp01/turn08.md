```python
import ctypes, hashlib, itertools, math, os, shutil, subprocess, tempfile, time
from pathlib import Path
from pysat.solvers import Solver

# Independently regenerate the profile table. At right endpoint j, L consists
# of its earlier blue neighbours. Q2 and Q4 remove all left endpoints not
# strictly beyond a possible previous left endpoint. Q3 and Q5 use a suffix
# union over strictly larger previous right endpoints.
filter_src = r'''
#include <cassert>
#include <cstdint>
#include <cstdio>
using U=uint32_t;
int w[20],count[4],total=0,survive[9];U ranks[4];
void dfs(int i,uint64_t code){
 if(i<20){
  for(int r=0;r<4;++r)if(count[r]<5&&(!r||count[r]<count[r-1])){
   w[i]=r;++count[r];ranks[r]|=1u<<i;
   dfs(i+1,code|(uint64_t(r)<<(2*i)));
   --count[r];ranks[r]^=1u<<i;
  }
  return;
 }
 ++total;
 U adj[20],ge[4],le[4],hi=0,lo=0;
 for(int r=0;r<4;r++){lo|=ranks[r];le[r]=lo;}
 for(int r=3;r>=0;r--){hi|=ranks[r];ge[r]=hi;}
 for(int j=0;j<20;j++)
  adj[j]=(ge[w[j]]&((1u<<j)-1))|(le[w[j]]&~((2u<<j)-1));
 int mask=0;
 for(int t=0;t<=8;t++){
  U two=0,four=0;bool bad=false;
  for(int j=19;j>=0;j--){
   U a=adj[(j+20-t)%20],L=((a<<t)|(a>>(20-t)))&((1u<<j)-1);
   if(L&four){bad=true;break;}
   U q3=L&two;
   if(q3){U low=q3&-q3;four|=L&-(low<<1);}
   two|=L&(L-1);
  }
  if(!bad){mask|=1<<t;++survive[t];}
 }
 if(mask)printf("%010llx %03x %03x\n",(unsigned long long)code,mask,mask);
}
int main(){dfs(0,0);assert(total==1662804);}
'''

def build(h,words):
    new=itertools.count(1).__next__; F=[]
    def unary(x,lim):
        if len(x)==1:return x
        k=len(x)//2
        a,b=unary(x[:k],lim),unary(x[k:],lim)
        z=[new() for _ in range(min(lim,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(z):
                    F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[k-1]])
                if k<len(z):
                    F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[k]])
        return z

    pairs=list(itertools.combinations(range(28),2));E={}
    for i,j in pairs:E[i,j]=E[j,i]=new()
    rem=8-h; extra=[]
    for i in range(28):
        base=7+int(i<h);cap=base+(rem if i!=h else 0)
        z=unary([E[i,j] for j in range(28) if j!=i],cap+1)
        F.extend([[z[base-1]],[-z[cap]]]);extra.extend(z[base:cap])
    D=unary(extra,rem+1) if rem else []
    if rem:F.append([-D[rem]])
    Q=[{}, {k:E[k] for k in pairs}]
    for r in range(1,5):
        nxt={}
        for u in range(28):
            seen=None
            line=([(i,u) for i in range(u)] if r%2 else
                  [(u,j) for j in reversed(range(u+1,28))])
            for k in line:
                if seen is not None:
                    if r==4:F.append([-seen,-E[k]])
                    else:
                        z=new();nxt[k]=z
                        F.extend([[-seen,-E[k],z],[-z,seen],[-z,E[k]]])
                if k in Q[r]:
                    a=Q[r][k]
                    if seen is None:seen=a
                    else:
                        z=new();F.extend([[-seen,z],[-a,z],[-z,seen,a]]);seen=z
        Q.append(nxt)
    slots={};lab={}
    for k in pairs:
        i,j=k;ls=[]
        for r in range(1,5):
            if k not in Q[r]:continue
            z=new();ls.append(z);lab[r,k]=z
            F.append([-z,Q[r][k]])
            F.extend([[-z,-Q[s][k]] for s in range(r+1,5) if k in Q[s]])
            slots.setdefault((r,j if r%2 else i),[]).append(z)
        F.append([-E[k],*ls])
    assert len(slots)==102
    missing=[]
    for ls in slots.values():
        z=new();missing.append(z);F.append([z,*ls])
        F.extend([[-z,-a] for a in ls])
        F.extend([[-a,-b] for a,b in itertools.combinations(ls,2)])
    M=unary(missing,rem//2+1);F.append([-M[-1]])
    for m in range(rem//2+1):
        if m:F.append([-M[m-1],-D[rem-2*m]])
        if rem>2*m:F.append([M[m],D[rem-2*m-1]])
    for (r,(i,j)),a in lab.items():
        for x in range(i+1,j):
            k=(x,j) if r%2 else (i,x)
            for s in range(1,r):
                if (s,k) in lab:F.append([-a,-lab[s,k]])
    P={k:-E[k] for k in pairs}
    for r in range(2,5):
        nxt={}
        for i in range(28):
            for j in range(i+r,27):
                z=new();nxt[i,j]=z
                for a in range(i+r-1,j):F.append([-P[i,a],E[a,j],z])
        P=nxt
    for (i,j),z in P.items():
        for f in range(j+1,28):F.append([-z,E[j,f],E[i,f]])
    seq=[*range(h+1,28),*range(h)]
    choices=[(w,m,new()) for w,m in words if m&((2<<h)-1)]
    F.append([s for w,m,s in choices])
    W=[[new() for _ in range(4)] for _ in range(20)]
    for k,row in enumerate(W):
        for r,a in enumerate(row):
            support=[s for w,m,s in choices if ((w>>(2*k))&3)==r]
            F.append([-a,*support]);F.extend([[-s,a] for s in support])
        F.extend([[-a,-b] for a,b in itertools.combinations(row,2)])
    S=[{b:new() for b in range(max(0,i-20),min(7,i)+1)} for i in range(28)]
    F.append([S[0][0]])
    for i,j in enumerate(seq):
        for b,z in S[i].items():
            for lit,nb in ((-E[h,j],b+1),(E[h,j],b)):
                F.append([-z,lit]+([S[i+1][nb]] if nb in S[i+1] else []))
    for b,y in S[27-h].items():
        t=h-7+b
        for w,m,s in choices:
            if t<0 or not(m&(1<<t)):F.append([-y,-s])
    R=[[new() for _ in range(4)] for _ in seq]
    for i,j in enumerate(seq):
        for b,z in S[i].items():
            if i-b<20:
                for r in range(4):F.append([-z,E[h,j],-W[i-b][r],R[i][r]])
    for i,j in itertools.combinations(range(27),2):
        for a in range(4):
            for b in range(a+1):F.append([-R[i][a],-R[j][b],E[seq[i],seq[j]]])
    return F,new()-1,E

checker=r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
struct W{int id,b;};
vector<vector<W>> ws;
vector<vector<int>> cs;
vector<signed char> val;
vector<int> tr;
unordered_map<uint64_t,int> db;
void grow(int lit){if(lit>=(int)val.size()){ws.resize((lit|1)+1);val.resize(ws.size());}}
bool put(int l){
 if(val[l])return val[l]>0;
 tr.push_back(l);val[l]=1;val[l^1]=-1;return true;
}
bool prop(size_t q){
 while(q<tr.size()){
  int f=tr[q++]^1;auto &v=ws[f];
  for(size_t j=0;j<v.size();){
   W w=v[j];if(val[w.b]>0){++j;continue;}
   auto &c=cs[w.id];
   if(c.empty()){v[j]=v.back();v.pop_back();continue;}
   if(c[0]==f)swap(c[0],c[1]);
   if(c[1]!=f)abort();
   int other=c[0];v[j].b=other;
   if(val[other]>0){++j;continue;}
   size_t t=2;while(t<c.size()&&val[c[t]]<0)++t;
   if(t<c.size()){
    swap(c[t],c[1]);ws[c[1]].push_back({w.id,other});
    v[j]=v.back();v.pop_back();
   }else{if(!put(other))return false;++j;}
  }
 }
 return true;
}
uint64_t key(const vector<int>& c){
 uint64_t k=0;
 for(uint64_t a:c){uint64_t x=a+0x9e3779b97f4a7c15ull;
  x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
  x=(x^(x>>27))*0x94d049bb133111ebull;k+=x^(x>>31);}
 return k;
}
bool add(const vector<int>& in,bool learned){
 vector<int> c;c.reserve(in.size());
 for(int l:in){if(val[l]>0)return true;if(!val[l])c.push_back(l);}
 if(c.empty())return false;
 if(c.size()==1){size_t q=tr.size();return put(c[0])&&prop(q);}
 int id=cs.size();ws[c[0]].push_back({id,c[1]});ws[c[1]].push_back({id,c[0]});
 cs.push_back(std::move(c));if(learned)db[key(in)]=id;return true;
}
int main(int argc,char**argv){
 FILE *cn=fopen(argv[1],"r"),*pf=fopen(argv[2],"rb");if(!cn||!pf)return 2;
 int n,m,l;if(fscanf(cn,"p cnf %d %d",&n,&m)!=2)return 2;
 grow(2*n+1);vector<int> c;
 for(int i=0;i<m;i++){c.clear();while(true){
  if(fscanf(cn,"%d",&l)!=1)return 2;if(!l)break;
  c.push_back(2*abs(l)+(l<0));}
  if(!add(c,false)){puts("VERIFIED by input propagation");return 0;}}
 unsigned long long adds=0,dels=0;int t;
 while((t=getc_unlocked(pf))!=EOF){
  if(t!='a'&&t!='d')return 3;
  c.clear();int u;
  while((u=getc_unlocked(pf))!=0){
   if(u==EOF)return 3;uint32_t x=u&127;int b=7;
   while(u&128){u=getc_unlocked(pf);if(u==EOF||b>=32)return 3;
    x|=uint32_t(u&127)<<b;b+=7;}
   if(x<2||x>10000000)return 3;grow(x);c.push_back(x);
  }
  if(t=='d'){
   ++dels;auto it=db.find(key(c));
   if(it!=db.end()){cs[it->second].clear();db.erase(it);}continue;
  }
  ++adds;size_t q=tr.size();bool ok=true;
  for(int l:c)if(!put(l^1)){ok=false;break;}
  if(ok)ok=prop(q);
  while(tr.size()>q){int l=tr.back();tr.pop_back();val[l]=val[l^1]=0;}
  if(ok){printf("non-RUP at %llu\n",adds);return 1;}
  if(!add(c,true)){printf("VERIFIED %llu RUP additions, %llu deletions\n",adds,dels);return 0;}
 }
 puts("missing contradiction");return 1;
}
'''

start=time.monotonic()
libc=ctypes.CDLL(None)
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp);cc=shutil.which("c++") or "g++"
    for src,name in ((filter_src,"filter"),(checker,"rup")):
        subprocess.run([cc,"-x","c++","-std=c++11","-O3","-","-o",str(wd/name)],
                       input=src,text=True,check=True)
    table=subprocess.check_output([str(wd/"filter")])
    digest=hashlib.sha256(table).hexdigest()
    assert digest=="a8d45ec2ec5888c6a4fd9e5d4324fafd76f66e1698185fb4059dfffa23e5a9c2"
    words=sorted((int(w,16),int(m,16)) for w,m,_ in (l.split() for l in table.splitlines()))
    print("Independent traversal-DP table:",len(words),"words,",
          sum(m.bit_count() for _,m in words),"word/split pairs; SHA256",digest,flush=True)
    counts={1:138853,2:122711,5:742777,6:384608,7:205159,8:90946,9:40119}
    for h in (2,3):
        F,nv,E=build(h,words);cn=wd/"case.cnf";pf=wd/"trace.drat"
        with cn.open("w") as f:
            print("p cnf",nv,len(F),file=f)
            f.writelines(" ".join(map(str,c))+" 0\n" for c in F)
        tick=time.monotonic()
        with Solver(name="cadical195",bootstrap_with=F,with_proof=True) as s:
            s.configure({"inprocessing":0});ans=None
            while ans is None and time.monotonic()-start<225:
                s.conf_budget(30000);ans=s.solve_limited()
            print("first full",h+1,"result",ans,"variables",nv,"clauses",len(F),
                  "solve seconds",round(time.monotonic()-tick,2),flush=True)
            if ans is None:break
            if ans is True:
                positive={x for x in s.get_model() if x>0}
                red={k for k in itertools.combinations(range(28),2) if E[k] not in positive}
                rc=ap=0
                for a,b,c,d,e,f in itertools.combinations(range(28),6):
                    rc+=all(k in red for k in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                    ap+=all(k not in red for k in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                print("red mask",hex(sum(1<<j for j,k in enumerate(itertools.combinations(range(28),2)) if k in red)),
                      "tuples",math.comb(28,6),"red cycles",rc,"blue paths",ap,flush=True)
                assert rc==ap==0
                break
            fd=os.dup(s.solver.prfile.fileno())
            assert libc.fflush(None)==0
        assert libc.fflush(None)==0
        with os.fdopen(fd,"rb") as f,pf.open("wb") as out:
            f.seek(0);shutil.copyfileobj(f,out)
        with pf.open("rb") as f:sha=hashlib.file_digest(f,"sha256").hexdigest()
        r=subprocess.run([str(wd/"rup"),str(cn),str(pf)],capture_output=True,text=True,
                         timeout=max(1,285-(time.monotonic()-start)))
        print("checker",r.returncode,r.stdout.strip(),"proof SHA256",sha,flush=True)
        r.check_returncode()
        assert r.stdout.startswith("VERIFIED ") and "RUP additions" in r.stdout
        counts[h+1]=int(r.stdout.split()[1])
    if len(counts)==9:
        print("Checked RUP additions by first full position:",[counts[i] for i in range(1,10)],
              "total",sum(counts.values()),flush=True)
```
