```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import itertools, subprocess, shutil, time, zlib, base64

# Self-contained: no files or Python state from a previous run.
G = [tuple((a*i+d)%11 for i in range(11)) for a in range(1,11) for d in range(11)]
def shapes(b,n):
    if not n:
        if not b:
            yield ()
        return
    for x in range(max(0,b-3*(n-1)),min(3,b)+1):
        for t in shapes(b-x,n-1):
            yield (x,)+t
def labels(n,k=0):
    if not n:
        yield ()
        return
    for x in range(min(k+1,3)):
        for t in labels(n-1,max(k,x+1)):
            yield (x,)+t
def norm(v):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in v)
def classes(b):
    seen=set()
    for sh in shapes(b,11):
        if 1 not in sh or 2 not in sh or sh in seen:
            continue
        p=[i for i in range(11) if sh[i] in (1,2)]
        stab=[]
        for g in G:
            t=tuple(sh[i] for i in g)
            seen.add(t)
            if t==sh:
                stab.append([p.index(g[i]) for i in p])
        used=set()
        for v in labels(len(p)):
            if v in used:
                continue
            used.update(norm(v[i] for i in h) for h in stab)
            f=[7 if x==3 else 0 for x in sh]
            for i,c in zip(p,v):
                f[i]=(1<<c)^(7 if sh[i]==2 else 0)
            yield sum(1<<i for i in range(33) if (f[i%11]>>(i%3))&1)

src=r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I=uint32_t; using Z=uint64_t;
const Z M=(1ULL<<33)-1;
int pc(Z x){return __builtin_popcountll(x);}
int hi(I x){return 31-__builtin_clz(x);}
int high(Z x){return 63-__builtin_clzll(x);}
Z rot(Z x,int t){return ((x<<t)&M)|(x>>(33-t));}
int put(I*p,I x){
    while(x){int k=hi(x); if(!p[k]){p[k]=x;return 1;} x^=p[k];}return 0;
}
struct Solver{
    Z B,g[32]{};
    I state;
    int b,s,d,u,w,nd=0,nfull=0,nocc=0,jj[33],hh[33];
    int nv=0,ne=0,nt=0;
    vector<int> splits;
    Solver(Z B,int s,int salt):B(B),s(s){
        state=I(B)^I(B>>32)*0x9e3779b9u^I(salt)*0x85ebca6bu^I(s+7)*0xc2b2ae35u;
        if(!state)state=1;
        b=0;
        int cnt[11]{};
        for(int i=0;i<33;i++)if(B>>i&1){
            cnt[i%11]++;jj[b]=i%11;hh[b++]=i%3;
        }
        d=b+s;
        for(int k:cnt){nd+=max(0,k-1);nfull+=k==3;nocc+=k!=0;}
        for(int w=1;w<=min(11,d/2);w++){
            int u=d-2*w;
            if(u<=11 && u>=nfull && u<=nocc+s && 2*w>=nd)splits.push_back(w);
        }
    }
    I rand32(){state^=state<<13;state^=state>>17;return state^=state<<5;}
    bool check(){
        Z all[33]{};
        for(int i=0;i<d;i++){
            Z a=g[i];
            while(a){
                int k=high(a);
                if(!all[k]){all[k]=a;break;}
                a^=all[k];
            }
            if(!a)return false;
        }
        set<Z> D;
        for(int t=0;t<11;t++){
            Z A=rot(B,3*t),piv[33]{},K[4]{};int nk=1;
            for(int j=0;j<d;j++){
                Z x=g[j];
                while(x&A){
                    int k=high(x&A);
                    if(!piv[k]){piv[k]=x;break;}
                    x^=piv[k];
                }
                if(!(x&A)){
                    if(nk==(1<<s))return false;
                    for(int i=0;i<nk;i++)K[nk+i]=K[i]^x;
                    nk*=2;
                }
            }
            if(nk!=(1<<s))return false;
            for(int i=1;i<nk;i++)
                for(int h:{0,11,22})D.insert(rot(K[i],h));
        }
        nv=D.size(); ne=nt=0;
        if(s==0)return D.empty();
        vector<Z> v(D.begin(),D.end());
        bool e[100][100]{};
        for(int j=0;j<nv;j++)for(int i=0;i<j;i++)if(D.count(v[i]^v[j])){
            if(s==1)return false;
            e[i][j]=true;ne++;
        }
        for(int i=0;i<nv;i++)for(int j=i+1;j<nv;j++)if(e[i][j])
            for(int k=j+1;k<nv;k++)if(e[i][k]&&e[j][k]){
                nt++;
                for(int l=k+1;l<nv;l++)
                    if(e[i][l]&&e[j][l]&&e[k][l])return false;
            }
        return true;
    }
    bool attempt(int it){
        if(splits.empty())return false;
        w=splits[it%splits.size()];u=d-2*w;
        I mask=(1u<<(2*w))-1,lo=mask/3,phase[11][3],U[11];
        for(int i=0;i<11;i++){
            I v=it%9==8 ? rand32()&mask : 1+rand32()%mask;
            if(it==0 && w==1)v=1;
            I a=v&lo,c=(v>>1)&lo;
            I h=c|((a^c)<<1);
            phase[i][0]=v;phase[i][1]=h;phase[i][2]=v^h;
        }
        I T[11][12]{};int len[11]{};
        for(int t=0;t<11;t++){
            I pw[24]{},py[24]{},pt[11]{};
            for(int z=0;z<b;z++){
                int i=(jj[z]+t)%11;
                I x=phase[i][hh[z]],y=1u<<i;
                while(x){
                    int k=hi(x);
                    if(!pw[k]){pw[k]=x;py[k]=y;break;}
                    x^=pw[k];y^=py[k];
                }
                if(!x){
                    if(len[t]==u||!put(pt,y))return false;
                    T[t][len[t]++]=y;
                }
            }
        }
        for(int j=0;j<u;j++){
            I q=0;
            if(j+1==u){
                I eq[11]{};int rhs[11]{};
                for(int t=0;t<11;t++)if(len[t]){
                    I x=T[t][0];int y=1;
                    while(x){
                        int k=hi(x);
                        if(!eq[k]){eq[k]=x;rhs[k]=y;break;}
                        x^=eq[k];y^=rhs[k];
                    }
                    if(!x&&y)return false;
                }
                q=rand32()&2047;
                for(int k=0;k<11;k++)if(eq[k] && ((__builtin_parity(q&eq[k]))!=rhs[k]))q^=1u<<k;
            }else{
                bool ok=false;
                for(int h=0;h<48&&!ok;h++){
                    q=1+rand32()%2047;ok=true;
                    for(int t=0;t<11&&ok;t++)if(len[t]==u-j){
                        bool nz=false;
                        for(int a=0;a<len[t];a++)if(__builtin_parity(q&T[t][a])){nz=true;break;}
                        if(!nz)ok=false;
                    }
                }
                if(!ok)return false;
            }
            U[j]=q;
            for(int t=0;t<11;t++){
                I pivot=0;int m=0;
                for(int a=0;a<len[t];a++){
                    I x=T[t][a];
                    if(__builtin_parity(x&q)){
                        if(!pivot){pivot=x;continue;}x^=pivot;
                    }
                    T[t][m++]=x;
                }
                len[t]=m;
            }
        }
        fill(g,g+d,0);
        for(int x=0;x<33;x++){
            I c=phase[x%11][x%3]<<u;
            for(int j=0;j<u;j++)c|=((U[j]>>(x%11)&1)<<j);
            for(;c;c&=c-1)g[__builtin_ctz(c)]|=1ULL<<x;
        }
        return check();
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 1;
    int budget[3]={atoi(argv[1]),atoi(argv[2]),atoi(argv[3])};
    int salt=atoi(argv[4]), detail=atoi(argv[5]); Z B;
    while(cin>>B){
        bool done=false;
        for(int s=0;s<=2&&!done;s++){
            Solver S(B,s,salt);
            for(int i=0;i<budget[s];i++)if(S.attempt(i)){
                cout<<B<<" "<<s<<" "<<i<<" "<<S.nv<<" "<<S.ne<<" "<<S.nt;
                if(detail)for(int j=0;j<S.d;j++)cout<<" "<<S.g[j];
                cout<<"\n";done=true;break;
            }
        }
    }
}
'''
def verify(B,s,g):
    words=[0]
    for v in g:
        words += [x^v for x in words]
    assert len(set(words))==1<<(B.bit_count()+s)
    M=(1<<33)-1
    R=lambda x,t: ((x<<t)&M)|(x>>(33-t))
    assert set(R(x,11) for x in words)==set(words)
    D=set()
    for t in range(33):
        k={v for v in words if v&R(B,t)==0}
        assert len(k)==1<<s
        D.update(k)
    D.remove(0)
    A={x:{y for y in D if y>x and x^y in D} for x in D}
    edges=sum(map(len,A.values()))
    triangles=0
    for x in D:
        for y in A[x]:
            common=A[x]&A[y]
            triangles+=len(common)
            assert all(not(A[z]&common) for z in common)
    assert (s==2 or edges==0) and (s or not D)
    return len(D),edges,triangles

start=time.monotonic()
counts=[24,192,1152,5164,18528,54336]
with TemporaryDirectory(prefix="mixed33-") as tmp:
    path=Path(tmp)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc,"C++ compiler unavailable"
    (path/"x.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3",str(path/"x.cpp"),"-o",str(path/"x")],check=True)
    bysize={b:list(classes(b)) for b in range(4,10)}
    assert [len(v) for v in bysize.values()]==counts
    remaining={b:v.copy() for b,v in bysize.items()}
    hits=Counter()
    examples={}
    for phase,(bud,salt) in enumerate([((24,3,2),19),((180,48,32),37),((2300,210,120),83)]):
        for b in range(4,10):
            old=remaining[b]
            seen=set()
            for j in range(0,len(old),128):
                if time.monotonic()-start>244:
                    break
                batch=old[j:j+128]
                out=subprocess.run([str(path/"x"),*map(str,(*bud,salt,1))],
                    input="".join(f"{B}\n" for B in batch),text=True,capture_output=True,check=True)
                for line in out.stdout.splitlines():
                    B,s,it,n,e,t,*g=map(int,line.split())
                    assert B in batch and B not in seen
                    key=(b,s)
                    if key not in examples:
                        assert verify(B,s,g)==(n,e,t)
                        examples[key]=(B,s,it,n,e,t,g)
                    hits[key]+=1
                    seen.add(B)
            remaining[b]=[B for B in old if B not in seen]
        print("stage",phase,"seconds",round(time.monotonic()-start,1),
              "cumulative by b: [s0,s1,s2,unresolved]",
              {b:[hits[b,s] for s in range(3)]+[len(remaining[b])] for b in bysize},flush=True)
        if time.monotonic()-start>244 or not any(remaining.values()):
            break
    for s in range(3):
        ks=[k for k in examples if k[1]==s]
        if ks:
            print("independently checked B,s,trial,|D|,edges,triangles,gens",examples[max(ks)],flush=True)
    for b,left in remaining.items():
        if len(left)<=100:
            print("pending",b,left)
        else:
            indexes={B:i for i,B in enumerate(bysize[b])}
            bits=sum(1<<indexes[B] for B in left)
            enc=base64.b85encode(zlib.compress(bits.to_bytes((len(bysize[b])+7)//8,"little"),9))
            if len(enc)<2800:
                print("pending enumeration bitmap zlib/b85",b,enc.decode())
            else:
                print("pending",b,"count",len(left),"first 18",left[:18])
```
