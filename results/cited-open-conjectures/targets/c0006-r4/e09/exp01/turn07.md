```python
import base64, ctypes, hashlib, itertools, os, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
from pysat.solvers import Solver

packed = """c-keCF^U^O5JlJE#DP!XWN%^x<<OvlpE(!IDZHrzrwxtc4utXMn#J-7d;*_9653q5FypFv(c^zUGyRz9jg8Ce{oUQC!e&cyAWGZ4yuOV|VY4MU5T#8_CMF~YqO``OF(Ek+rFABq3CV#dZ7>;3NDf44yQk&uO&m87$F1Z*lr}M$n2;QZ(i)S-gycY!)|qrBBnP6j!DKKYIS{4oe=iSVRM>1u4n%3YBSuGzju;&=I%0HO9?~cgMwJ|h(i%@`JcZ;yl-8MaCL{-<w84u8FCsY*rR^>p_rh^69QVR;FC3T2#DwHPl-8IuCL{-<w9ce6Avq9b{NBrb9ygJ{cP0m-wEdM2aODGB`2bfwz?Bd1yu3@JL>N_aAWEB_mv3p52%}04L}`tuG@e3oAWG{@IunuuQQF`|gBOt;h|=~qjBXg+FuGxM!{}vsUw1l?cRG^;QO2EKzSo@&<ekpsK$LN(m(O*l19_)2IS^&s>6&yVBnP65JH7m^I~~Y7oymbHZTEAnUn&vDt>i$IHZhr)kQ|888k5F^<Uo|xnRF&32copWWH2E)5T)&Zt@QyC@c}A15T)%N*AHow2%}04L}}CG`Xh}JVN}V1D6R37##2ZRL}{H#XF_ryN*lar@FJ1}QQH21(E+0aMhA=z7|j^X7|j^X7|j^X7|j^X7|j^X7|rXKG)ja~B?qFk&ZILTIS{3ddHt70i7=|<K$NyWVRXXigwYA36GrFtV;UvGsFDLw+H_w3q){S_Dmf6Pwe$KljS^v0$$==XGwDo74n%3=ysl}K2%}04RQL~Zk6V)"""
raw=zlib.decompress(base64.b85decode(packed))
words=[(int.from_bytes(raw[i:i+5],"little"),int.from_bytes(raw[i+5:i+7],"little"))
       for i in range(0,len(raw),7)]
assert len(words)==285 and sum(m.bit_count() for _,m in words)==845
pairs=list(itertools.combinations(range(28),2))

def build(h):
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

    E={}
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
    return F,new()-1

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
  if(t!='a'&&t!='d'){printf("bad opcode %d at %ld\n",t,ftell(pf)-1);return 3;}
  c.clear();int u;
  while((u=getc_unlocked(pf))!=0){
   if(u==EOF){printf("EOF in clause after %llu adds\n",adds);return 3;}
   uint32_t x=u&127;int b=7;
   while(u&128){u=getc_unlocked(pf);if(u==EOF||b>=32){
    printf("invalid varint at %ld\n",ftell(pf));return 3;}
    x|=uint32_t(u&127)<<b;b+=7;}
   if(x<2||x>10000000){printf("invalid literal %u at %ld\n",x,ftell(pf));return 3;}
   grow(x);c.push_back(x);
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
 printf("proof ended without contradiction at %llu additions\n",adds);return 1;
}
'''
start=time.monotonic()
libc=ctypes.CDLL(None)
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp);exe=wd/"rup"
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++11","-O3","-","-o",str(exe)],
                   input=checker,text=True,check=True)
    for h in (4,0,1,2,3):
        if time.monotonic()-start>242:break
        F,nv=build(h);cn=wd/"case.cnf";pf=wd/"trace.drat"
        with cn.open("w") as f:
            print("p cnf",nv,len(F),file=f)
            f.writelines(" ".join(map(str,c))+" 0\n" for c in F)
        tick=time.monotonic()
        with Solver(name="cadical195",bootstrap_with=F,with_proof=True) as s:
            s.configure({"inprocessing":0});ans=None
            while ans is None and time.monotonic()-start<261:
                s.conf_budget(30000);ans=s.solve_limited()
            print("first full",h+1,"result",ans,"vars/clauses",nv,len(F),
                  "solve seconds",round(time.monotonic()-tick,2),flush=True)
            if ans is None:break
            if ans:
                pos={x for x in s.get_model() if x>0}
                red={k for j,k in enumerate(pairs,1) if j not in pos}
                rc=ap=0
                for a,b,c,d,e,f in itertools.combinations(range(28),6):
                    rc+=all(k in red for k in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                    ap+=all(k not in red for k in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                print("red mask, cycles, paths",hex(sum(1<<j for j,k in enumerate(pairs) if k in red)),rc,ap)
                assert rc==ap==0
                break
            fd=os.dup(s.solver.prfile.fileno())
            before=os.fstat(fd).st_size
            assert libc.fflush(None)==0
        # The duplicate descriptor survives CaDiCaL's destructor and its final flush.
        assert libc.fflush(None)==0
        with os.fdopen(fd,"rb") as f,pf.open("wb") as out:
            f.seek(0);shutil.copyfileobj(f,out)
        size=pf.stat().st_size
        with pf.open("rb") as f:
            sha=hashlib.file_digest(f,"sha256").hexdigest()
            f.seek(max(0,size-32));tail=f.read().hex()
        print("bytes before/after final flush",before,size,"proof SHA256",sha,"tail",tail,flush=True)
        try:
            r=subprocess.run([str(exe),str(cn),str(pf)],text=True,capture_output=True,
                             timeout=max(1,286-(time.monotonic()-start)))
            print("checker",r.returncode,r.stdout.strip(),r.stderr[:200],flush=True)
        except subprocess.TimeoutExpired:
            print("checker exceeded remaining time",flush=True)
            break
```
