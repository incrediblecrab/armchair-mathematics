```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, json, shutil, subprocess, zlib, time

live8 = {
5:"c-n1{Q4YW$2tzN#hi<XpSq%5T#xl(|DGOi4@}Q0}n%vc0s>`EliL!1I!HekC?Gc-`%Pbc=%~14X^Xjym*3ZTf8XyE10Y)fIC{Gv}I)z5k0f6)oNHJIN7F#L%Px_2Po>Qj3C-?=`=5uc",
4:"c-noGOAdoT3_~x(qR={_XF=Tm8dX2giC<c=iZyn|7UON(Zqxg_@6)_b-+8_`Fc(0^kTb##WSLb2bj-_h){ptQU;yGga9oit8Xs`-f)+woLN|kih2lbSp}0_77*G$Y2i1e>38|!1QfdWnCGU=3K@DOwF&8lxAp|i5F$BS}=vc59SQlIu(9RYyTH3brAHP<l(8QdCP{dG#1O#)kdka?@AD%<=`Swm|F(@Dv-#0u!E|tT>J`nI$6OYmd2V%4^?I<*j5oATIdrAbFypTk{f;lz!{?}w}m$hxy_L&+<b&~2NqhUwK&ZZL8Vogy-(;FZ1{s3*bfS3",
3:"c-nQ9TaLpp3<EEek4-alwr2@?|7&a?+r+R(@E>7P5-rfjacs-?+#k#OSiVS}r$;g%DUkb#uzb%GxxJ9|tn|o!B3D0SN1wC)7`RR#!p7K<i?NGsx`<Rk1TjHGFhY)z-{3ldrr3<VPZ!%nMrJ`;#9BnUiI8LDOyqHsuKqIIOR>2<hUi_`tC<1Jc@ZIFWQ5$WtZ#R*-@4&%_~!5?Fj^6>h*!ibMy2D@ap|~pQ|ac?&82tM*j?jSgM$JU3EVu?CEO+4CEO*{CEO+4CDbL{CDf%9SsIUBoiI8|e3WR<tw`$k6K*pq$?PFs#JIi{`Y8CLpzfoF;)YVBfB)I`Lyu-q#Jx_<HQqM<7t!3FlY7eAA#JxYmMLPi3eqx4%P=kDl%fPx391q)lu{|RBD5*-BF<9;7^Qvx#y<W4cw9Gj"
}
def pack(o):
    return base64.b85encode(zlib.compress(json.dumps(o,separators=(",",":")).encode(),9)).decode()

def axes(k):
    seen=set()
    for tail in combinations(range(2,37),k-2):
        A=(0,1)+tail
        if A not in seen:
            yield A
            seen.update(tuple(sorted((x-a)*pow((b-a)%37,-1,37)%37 for x in A))
                        for a in A for b in A if a!=b)

src=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using M=uint64_t;
struct Site { int id; M cost; };
constexpr int N=37*36;
unsigned char b[N][N];
int iv[37],y[N],k,lim,A[6],sel[38],height[37];
M ax[N],base,bit[38];
vector<Site> pool[38];
map<M,int> out;

void visit(int n,M B,M U){
    auto &v=pool[n];
    for(size_t i=0;i<v.size();++i){
        auto [id,S]=v[i];
        int h=y[id],f=height[h];
        if(f>=k || (h!=1 && f>=height[1]))continue;
        M C=B|S;
        int d=__builtin_popcountll(C);
        if(k+n+1+d>36)continue;
        int counts[37]={};
        bool valid=true;
        for(int j=0;j<n;++j){
            int s=b[id][sel[j]];
            if(s<37 && 1+(++counts[s])+int((ax[id]>>s)&1)>k){
                valid=false;break;
            }
        }
        if(!valid)continue;
        M V=U+(M(1)<<(6*f));
        auto t=out.emplace(V,d);
        if(!t.second)t.first->second=min(t.first->second,d);
        if(k+n+2+d>36)continue;
        sel[n]=id; ++height[h];
        auto &w=pool[n+1]; w.clear();
        for(size_t j=i+1;j<v.size();++j){
            int q=v[j].id,hq=y[q];
            if(height[hq]>=k || (hq!=1 && height[hq]>=height[1] && h!=1))continue;
            M S1=v[j].cost|bit[b[id][q]];
            if(__builtin_popcountll(C|S1)<=lim)w.push_back({q,S1});
        }
        if(!w.empty())visit(n+1,C,V);
        --height[h];
    }
}
int main(){
    for(int i=1;i<37;++i)for(int j=1;j<37;++j)if(i*j%37==1)iv[i]=j;
    for(int i=0;i<37;++i)bit[i]=M(1)<<i;
    for(int i=0;i<N;++i)y[i]=i/37+1;
    for(int i=0;i<N;++i)for(int j=0;j<N;++j)
        b[i][j]=(y[i]==y[j]?37:(37+j%37-i%37)*iv[(37+y[i]-y[j])%37]%37);
    for(auto &v:pool)v.reserve(N);
    while(scanf("%d%d",&k,&lim)==2){
        base=0;out.clear();pool[1].clear();
        for(int j=0;j<k;++j){
            if(scanf("%d",A+j)!=1)return 2;
            base|=bit[A[j]];
        }
        sel[0]=0;height[1]=1;out[1]=k;
        for(int id=1;id<N;++id){
            ax[id]=0;
            for(int j=0;j<k;++j)ax[id]|=bit[(37+A[j]-id%37)*iv[y[id]]%37];
            M S=ax[id]|bit[b[0][id]];
            if(__builtin_popcountll(base|S)<=lim)pool[1].push_back({id,S});
        }
        visit(1,base,1);
        for(auto [U,d]:out)printf("%llu:%d ",(unsigned long long)U,d);
        puts("");
    }
}
"""

def readlocal(exe, R, cut, timeout):
    if not R:
        return {}
    s="".join(f"{len(A)} {cut} "+" ".join(map(str,A))+"\n" for A in R)
    lines=subprocess.check_output([exe],input=s,text=True,timeout=timeout).splitlines()
    assert len(lines)==len(R)
    return {A:tuple(tuple(map(int,t.split(":"))) for t in l.split()) for A,l in zip(R,lines)}

@cache
def decode(key):
    return () if not key else (key&63,)+decode(key>>6)

@cache
def parts(n,f,hi=36):
    if not n:return ((),)
    if not f:return ()
    return tuple((a,)+t for a in range((n+f-1)//f,min(n,hi)+1)
                 for t in parts(n-a,f-1,a))

qs=[q for q in range(1,37) if 36%q==0]
K=[[min(q*((a+q-1)//q+(b+q-1)//q-1) for q in qs)
    for b in range(37)] for a in range(37)]
@cache
def raw(U,V):
    out=[0]*(len(U)+len(V)-1)
    for i,a in enumerate(U):
        for j,b in enumerate(V):out[i+j]=max(out[i+j],K[a][b])
    return tuple(out)

@cache
def choices(k,d,E,r,row,known):
    f=min(k,d-k+1)
    cap=min(36-k-d,E+(r-2)*f,gcd(k-1,36) if d==k else 36)
    opts=([decode(key) for key,c in row if c<=d and sum(decode(key))<=cap]
          if known else [U for n in range(1,cap+1) for U in parts(n,f)])
    return tuple(sorted((u for u in opts if sum(max(0,a-r+2) for a in u)<=E),
                        key=lambda u:(-sum(u),u)))

@cache
def check(k,D,O):
    r=len(D); E=36-sum(D)
    if not all(O) or sum(sum(us[0]) for us in O)<37-k:return 0
    order=sorted(range(r),key=lambda i:(len(O[i]),D[i],i))
    counts=[[sum(d>=h for d in D)-(D[i]>=h)-(D[j]>=h)
             for h in range(1,2*k)] for i in range(r) for j in range(r)]
    selected=[]
    def visit(l,left,w,L):
        if l==r:return left==0
        i=order[l]
        start=selected[-1][1] if l and D[i]==D[order[l-1]] else 0
        for a in range(start,len(O[i])):
            U=O[i][a]; n=sum(U); rem=left-n
            if rem<r-l-1 or w+n+D[i]>36+k:continue
            nw=max(w,n+D[i])
            if rem>sum(min(sum(O[j][0]),36+k-nw-D[j],
                           n if D[j]==D[i] else 36) for j in order[l+1:]):continue
            T=list(L)
            for j,_,V in selected:
                c=counts[i*r+j]
                for h,b in enumerate(raw(U,V)):T[h]=max(T[h],b-c[h])
            for h in range(2*k-3,-1,-1):T[h]=max(T[h],T[h+1])
            if sum(T)>E:continue
            selected.append((i,a,U))
            ok=visit(l+1,rem,nw,T)
            selected.pop()
            if ok:return True
        return False
    return 2 if visit(0,37-k,0,[0]*(2*k-1)) else 1

with TemporaryDirectory() as td:
    exe=str(Path(td)/"planar")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-mpopcnt","-","-o",exe],
                   text=True,input=src,check=True)
    for k in (5,4,3):
        R=list(axes(k))
        tick=time.monotonic()
        data=readlocal(exe,R,9,65)
        sig={A:tuple(t for t in row if t[1]<=8) for A,row in data.items()}
        cat=sorted(set(sig.values()))
        assert len(cat)=={5:23,4:25,3:7}[k]
        ix={s:i for i,s in enumerate(cat)}
        old=json.loads(zlib.decompress(base64.b85decode(live8[k])))
        live={tuple(D):[A for A in R if (mask>>ix[sig[A]])&1] for D,mask in old}
        assert sum(map(len,live.values()))=={5:377,4:99,3:126}[k]
        for cut in (9,10):
            if cut>9:
                need=sorted({A for D,aa in live.items() if cut in D for A in aa})
                data.update(readlocal(exe,need,cut,65))
            counts=Counter()
            failures=[];new={}
            for D,aa in live.items():
                states=[]
                for A in aa:
                    O=tuple(choices(k,d,36-sum(D),len(D),data[A] if d<=cut else (),d<=cut)
                            for d in D)
                    states.append(check(k,D,O))
                stage=max(states)
                counts[stage]+=1
                failures.append((D,stage))
                if stage==2:new[D]=[A for A,v in zip(aa,states) if v==2]
            live=new
            print("k",k,"through",cut,"first failure (total, joint), live:",
                  [counts[i] for i in range(3)],"remaining orbit pairs",sum(map(len,live.values())),
                  "elapsed",round(time.monotonic()-tick,2),flush=True)
            print("budget stage ledger JSON",pack(failures),flush=True)
        readable=[(D,aa) for D,aa in live.items()]
        print("remaining exact (budget,axes) JSON",pack(readable))
        print("unresolved requirements",sorted({(d,A) for D,aa in readable for d in D if d>10 for A in aa}))
        if len(live)<=15:print("remaining",readable)
        print(flush=True)
```
