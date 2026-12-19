```python
import base64, hashlib, itertools, math, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
from pysat.formula import IDPool
from pysat.solvers import Solver

packed = """c-keCF^U^O5JlJE#DP!XWN%^x<<OvlpE(!IDZHrzrwxtc4utXMn#J-7d;*_9653q5FypFv(c^zUGyRz9jg8Ce{oUQC!e&cyAWGZ4yuOV|VY4MU5T#8_CMF~YqO``OF(Ek+rFABq3CV#dZ7>;3NDf44yQk&uO&m87$F1Z*lr}M$n2;QZ(i)S-gycY!)|qrBBnP6j!DKKYIS{4oe=iSVRM>1u4n%3YBSuGzju;&=I%0HO9?~cgMwJ|h(i%@`JcZ;yl-8MaCL{-<w84u8FCsY*rR^>p_rh^69QVR;FC3T2#DwHPl-8IuCL{-<w9ce6Avq9b{NBrb9ygJ{cP0m-wEdM2aODGB`2bfwz?Bd1yu3@JL>N_aAWEB_mv3p52%}04L}`tuG@e3oAWG{@IunuuQQF`|gBOt;h|=~qjBXg+FuGxM!{}vsUw1l?cRG^;QO2EKzSo@&<ekpsK$LN(m(O*l19_)2IS^&s>6&yVBnP65JH7m^I~~Y7oymbHZTEAnUn&vDt>i$IHZhr)kQ|888k5F^<Uo|xnRF&32copWWH2E)5T)&Zt@QyC@c}A15T)%N*AHow2%}04L}}CG`Xh}JVN}V1D6R37##2ZRL}{H#XF_ryN*lar@FJ1}QQH21(E+0aMhA=z7|j^X7|j^X7|j^X7|j^X7|j^X7|rXKG)ja~B?qFk&ZILTIS{3ddHt70i7=|<K$NyWVRXXigwYA36GrFtV;UvGsFDLw+H_w3q){S_Dmf6Pwe$KljS^v0$$==XGwDo74n%3=ysl}K2%}04RQL~Zk6V)"""
raw=zlib.decompress(base64.b85decode(packed))
words=[(int.from_bytes(raw[i:i+5],"little"),int.from_bytes(raw[i+5:i+7],"little"))
       for i in range(0,len(raw),7)]
assert len(words)==285 and sum(m.bit_count() for _,m in words)==845

def verify(n,mask):
    pairs=list(itertools.combinations(range(n),2))
    red={k for i,k in enumerate(pairs) if mask>>i&1}
    rc=ap=0
    for a,b,c,d,e,f in itertools.combinations(range(n),6):
        rc+=all(k in red for k in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap+=all(k not in red for k in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    return math.comb(n,6),len(red),rc,ap

lo=int("154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40",16)
print("27-mask: tuples, red edges, red cycles, blue paths:",verify(27,lo),flush=True)

def build(h):
    p=IDPool();new=p.id;F=[]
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

    n=28;pairs=list(itertools.combinations(range(n),2));E={}
    for i,j in pairs:E[i,j]=E[j,i]=new()
    rem=8-h; extra=[]
    for i in range(n):
        base=7+int(i<h);cap=base+(rem if i!=h else 0)
        z=unary([E[i,j] for j in range(n) if i!=j],cap+1)
        F.extend([[z[base-1]],[-z[cap]]])
        extra.extend(z[base:cap])
    D=unary(extra,rem+1) if rem else []
    if rem:F.append([-D[rem]])

    Q=[{}, {k:E[k] for k in pairs}]
    for r in range(1,5):
        nxt={}
        for u in range(n):
            seen=None
            line=([(i,u) for i in range(u)] if r%2 else
                  [(u,j) for j in reversed(range(u+1,n))])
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
    # Extra degree beyond the obligatory h, plus twice the empty slots, is 8-h.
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
        for i in range(n):
            for j in range(i+r,n-1):
                z=new();nxt[i,j]=z
                for a in range(i+r-1,j):F.append([-P[i,a],E[a,j],z])
        P=nxt
    for (i,j),z in P.items():
        for f in range(j+1,n):F.append([-z,E[j,f],E[i,f]])

    seq=[*range(h+1,n),*range(h)]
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
    return F,E,p.top

# Independent forward RUP checker. It accepts a proof only after unit
# propagation contradicts the original CNF plus already-checked additions.
checker=r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
using namespace std;
vector<signed char> val;
vector<vector<int>> watches,clauses;
vector<int> trail;
unordered_map<uint64_t,int> learned;
int ix(int l){return 2*abs(l)+(l<0);}
int value(int l){return l>0?val[l]:-val[-l];}
void grow(int v){if(v>=(int)val.size()){val.resize(v+1);watches.resize(2*v+2);}}
bool put(int l){
 int x=value(l);if(x)return x>0;
 val[abs(l)]=l>0?1:-1;trail.push_back(l);return true;
}
bool propagate(size_t q){
 while(q<trail.size()){
  int f=-trail[q++];auto &ws=watches[ix(f)];
  for(size_t j=0;j<ws.size();){
   int id=ws[j];auto &c=clauses[id];
   if(c.empty()){ws[j]=ws.back();ws.pop_back();continue;}
   if(c[0]==f)swap(c[0],c[1]);
   if(c[1]!=f)abort();
   if(value(c[0])>0){++j;continue;}
   size_t t=2;while(t<c.size()&&value(c[t])<0)++t;
   if(t<c.size()){
    swap(c[1],c[t]);watches[ix(c[1])].push_back(id);
    ws[j]=ws.back();ws.pop_back();
   }else{if(!put(c[0]))return false;++j;}
  }
 }
 return true;
}
uint64_t key(const vector<int>& c){
 uint64_t k=0;
 for(int l:c){uint64_t x=ix(l)+0x9e3779b97f4a7c15ull;
  x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
  x=(x^(x>>27))*0x94d049bb133111ebull;k+=x^(x>>31);}
 return k;
}
bool add(const vector<int>& in,bool save){
 vector<int> c;
 for(int a:in){if(value(a)>0)return true;if(!value(a))c.push_back(a);}
 if(c.empty())return false;
 if(c.size()==1){size_t q=trail.size();return put(c[0])&&propagate(q);}
 int id=clauses.size();
 watches[ix(c[0])].push_back(id);watches[ix(c[1])].push_back(id);
 clauses.push_back(std::move(c));if(save)learned[key(in)]=id;return true;
}
int main(int argc,char**argv){
 FILE *cn=fopen(argv[1],"r"),*pf=fopen(argv[2],"rb");if(!cn||!pf)return 2;
 int n,m;if(fscanf(cn,"p cnf %d %d",&n,&m)!=2)return 2;grow(n);
 vector<int> c;int l;
 for(int i=0;i<m;i++){c.clear();while(fscanf(cn,"%d",&l)==1&&l)c.push_back(l);
  if(!add(c,false)){puts("input itself unit-inconsistent");return 0;}}
 unsigned long long adds=0,dels=0;int t;
 while((t=fgetc(pf))!=EOF){
  if(t!='a'&&t!='d'){printf("unrecognized binary opcode %d\n",t);return 3;}
  c.clear();int u;
  while((u=fgetc(pf))!=0){
   if(u==EOF)return 3;uint32_t x=u&127;int b=7;
   while(u&128){u=fgetc(pf);if(u==EOF||b>=32)return 3;x|=uint32_t(u&127)<<b;b+=7;}
   int v=x>>1;if(!v)return 3;grow(v);c.push_back((x&1)?-v:v);
  }
  if(t=='d'){
   ++dels;auto it=learned.find(key(c));
   if(it!=learned.end()){clauses[it->second].clear();learned.erase(it);}continue;
  }
  ++adds;size_t q=trail.size();bool ok=true;
  for(int a:c)if(!put(-a)){ok=false;break;}
  if(ok)ok=propagate(q);
  while(trail.size()>q){val[abs(trail.back())]=0;trail.pop_back();}
  if(ok){printf("non-RUP addition %llu length %zu\n",adds,c.size());return 1;}
  if(!add(c,true)){
   printf("VERIFIED root contradiction after %llu RUP additions (%llu deletions read)\n",adds,dels);
   return 0;
  }
 }
 puts("proof ended without a checked contradiction");return 1;
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp);exe=wd/"rup"
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++11","-O3","-","-o",str(exe)],
                   input=checker,text=True,check=True)
    for h in (5,8,7,6,4,3,2,1,0):
        if time.monotonic()-start>228:break
        F,E,nv=build(h)
        with Solver(name="cadical195",bootstrap_with=F,with_proof=True) as s:
            # Disable inprocessing so ordinary learned clauses have RUP proofs.
            s.configure({"inprocessing":0})
            ans=None;tick=time.monotonic()
            while ans is None and time.monotonic()-tick<85 and time.monotonic()-start<253:
                s.conf_budget(30000);ans=s.solve_limited()
            print("first full",h+1,"joint result",ans,"vars/clauses",nv,len(F),
                  "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-tick,2),flush=True)
            if ans is True:
                positive=set(x for x in s.get_model() if x>0)
                mask=sum(1<<j for j,k in enumerate(itertools.combinations(range(28),2)) if E[k] not in positive)
                result=verify(28,mask);print("28-mask",hex(mask),"verification",result,flush=True)
                assert result[-2:]==(0,0)
                break
            if ans is not False:continue
            cn=wd/"case.cnf";pf=wd/"case.drat"
            with cn.open("w") as out:
                print("p cnf",nv,len(F),file=out)
                out.writelines(" ".join(map(str,c))+" 0\n" for c in F)
            f=s.solver.prfile;f.seek(0)
            with pf.open("wb") as out:shutil.copyfileobj(f,out)
        with pf.open("rb") as f:sha=hashlib.file_digest(f,"sha256").hexdigest()
        print("proof bytes",pf.stat().st_size,"sha256",sha,flush=True)
        try:
            r=subprocess.run([str(exe),str(cn),str(pf)],text=True,capture_output=True,
                             timeout=max(1,min(85,275-(time.monotonic()-start))))
            print("checker",r.returncode,r.stdout.strip(),r.stderr[:200],flush=True)
        except subprocess.TimeoutExpired:
            print("checker timed out; this trace is not yet certified",flush=True)
```
