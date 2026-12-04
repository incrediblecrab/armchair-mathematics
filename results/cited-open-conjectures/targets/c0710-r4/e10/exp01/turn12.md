```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from math import comb
import base64, zlib
import numpy as np

# Audit the ranking by Q-isomorphism, not just by affine equivalence.
packed = "c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"
passes = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
          (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
          (0,1,2,12,53,55),(0,1,11,30,41,52)]
trials = [
(0,1,2,24,53,55),passes[0],(0,1,2,52,53,55),(0,1,2,31,53,54),passes[1],passes[2],
(0,1,10,41,53,54),(0,1,13,38,53,54),(0,1,30,52,53,55),(0,1,10,32,51,54),
(0,1,10,23,53,54),(0,1,9,31,53,54),(0,1,13,31,53,54),(0,1,2,41,53,54),
(0,1,2,10,53,54),(0,1,11,30,52,55),(0,1,12,52,53,55),(0,1,10,41,51,54),
(0,1,11,23,52,54),(0,1,2,45,53,55),passes[3],(0,1,11,30,52,54),
(0,1,11,44,52,54),passes[4],(0,1,2,11,52,55),passes[5],(0,2,3,26,53,55),
(0,1,2,24,48,53),passes[6],passes[7]]
cpp=r'''
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
U ban4[57][57][57]; int t[13],sp[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
void dfs(int d,U m,U av){
 if(d==13){fwrite(&m,8,1,stdout);return;}
 const int ix[]={0,12,1,11,2,10,3,9,4,8,5,7,6};int k=ix[d],l=0,h=56;
 for(int j=0;j<d;j++){int i=ix[j];if(i<k)l=max(l,t[i]+sp[k-i+1]);else h=min(h,t[i]-sp[i-k+1]);}
 if(l>h)return;U b=av&((2ULL<<h)-(1ULL<<l));
 while(b){int x=__builtin_ctzll(b);b&=b-1;U a=av&~(1ULL<<x);
 for(int j=0;j<d;j++)for(int i=0;i<j;i++)a&=~ban4[x][t[ix[j]]][t[ix[i]]];
 t[k]=x;dfs(d+1,m|(1ULL<<x),a);}
}
int C[57][6],sf[57]; using Six=array<int,6>; using Key=array<int,7>;
int id(const Six&a){int v=1;for(int j=1;j<=5;j++)v+=C[a[j]-a[0]-1][j];return v;}
Key invariant(const Six&a){
 Key best;best.fill(INT_MAX);
 for(int ori:{-1,1})for(int j=0;j<6;j++){
 int s[6];for(int i=0;i<6;i++)s[i]=a[(12+j+ori*i)%6];
 int l=s[0],m=s[1],r=s[5];Key k{};
 // Send l,m,r to 0,1,infinity on the branch line of y^2=prod(z-s).
 for(int i=2;i<=4;i++){int n=(m-r)*(s[i]-l),d=(m-l)*(s[i]-r);
 int g=gcd(n,d)*(d>0?1:-1);k[2*i-4]=n/g;k[2*i-3]=d/g;}
 // Odd quintic twist after this substitution, in Q*/Q*2.
 int v=1;for(int b:{m-l,s[2]-r,s[3]-r,s[4]-r}){
 int h=sf[abs(b)]*(b>0?1:-1),g=gcd(v,h);v=(v/g)*(h/g);}
 k[6]=v;best=min(best,k);}
 return best;
}
int main(int argc,char**argv){
 if(argc==1){unsigned char s[4]={};while(fread(s+1,1,3,stdin)==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int j=0;j<4;j++)v[j]=a+g*(r?s[3]-s[j]:s[j]);sort(v.begin(),v.end());
 do{ban4[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));}}
 dfs(0,0,(1ULL<<57)-1);return 0;}
 for(int i=0;i<=56;i++){C[i][0]=1;for(int j=1;j<=min(5,i);j++)C[i][j]=(i==j?1:C[i-1][j-1]+C[i-1][j]);
 if(i){int n=i;for(int p=2;p*p<=n;p++)while(n%(p*p)==0)n/=p*p;sf[i]=n;}}
 int K=C[56][5]+1;vector<int> gid(K),canonical(K);map<Key,int> groups;
 vector<vector<int>> aliases(1); Six a{},b,c;
 for(a[5]=5;a[5]<=56;a[5]++)for(a[4]=4;a[4]<a[5];a[4]++)for(a[3]=3;a[3]<a[4];a[3]++)
 for(a[2]=2;a[2]<a[3];a[2]++)for(a[1]=1;a[1]<a[2];a[1]++){
 int g=0;for(int s:a)g=gcd(g,s);int u=0;
 for(int i=0;i<6;i++){b[i]=a[i]/g;c[i]=(a[5]-a[5-i])/g;u|=1<<(b[i]%7);}
 if(__builtin_popcount(u)!=6)continue;Six t=min(b,c);int h=id(t);
 if(!gid[h]){Key k=invariant(t);auto it=groups.emplace(k,int(groups.size()+1));
 int j=it.first->second;if(it.second)aliases.emplace_back();gid[h]=j;aliases[j].push_back(h);}
 canonical[id(a)]=h;}
 vector<array<int,9>> hist(aliases.size());vector<int>stamp(aliases.size()),seen(K);
 vector<Six> subs;for(int z=0;z<8192;z++)if(__builtin_popcount(unsigned(z))==6){
 Six w;int k=0;for(int i=0;i<13;i++)if(z>>i&1)w[k++]=i;subs.push_back(w);}
 U m;int count=0;unsigned char bucket;
 while(fread(&m,8,1,stdin)==1){assert(fread(&bucket,1,1,stdin)==1);count++;
 int v[13],k=0;while(m){v[k++]=__builtin_ctzll(m);m&=m-1;}assert(k==13&&bucket<9);
 for(const auto&s:subs){for(int i=0;i<6;i++)a[i]=v[s[i]];int h=canonical[id(a)];if(!h)continue;
 seen[h]=1;int j=gid[h];if(stamp[j]!=count){stamp[j]=count;hist[j][bucket]++;}}}
 for(int j=1;j<(int)aliases.size();j++)if(accumulate(hist[j].begin(),hist[j].end(),0)){
 for(int h:aliases[j])if(seen[h]){int pair[]={j,h};fwrite(pair,4,2,stdout);fwrite(hist[j].data(),4,9,stdout);}}
}
'''
def hit(M,S):
    out=np.zeros(len(M),bool);D=S[-1]
    for g in range(1,56//D+1):
        for a in range(57-g*D):
            for T in (S,tuple(D-s for s in reversed(S))):
                m=sum(1<<(a+g*s) for s in T);out|=((M&m)==m)
    return out
def key(S):
    return 1+sum(comb(s-1,i) for i,s in enumerate(S[1:],1))
def decode(k):
    k=int(k)-1;s=[]
    for j in range(5,0,-1):
        a=j-1
        while comb(a+1,j)<=k:a+=1
        k-=comb(a,j);s.append(a+1)
    return (0,*reversed(s))
with TemporaryDirectory() as td:
    p=Path(td);(p/"iso.cpp").write_text(cpp);exe=str(p/"iso")
    run(["g++","-O3","-std=c++17",str(p/"iso.cpp"),"-o",exe],check=True)
    M=np.frombuffer(run([exe],input=zlib.decompress(base64.b85decode(packed)),stdout=PIPE,check=True).stdout,"<u8")
    M=M[~hit(M,(0,3,4,10,13))]
    bucket=np.full(len(M),8,np.uint8)
    for i,S in enumerate(passes):bucket[(bucket==8)&hit(M,S)]=i
    records=np.empty(len(M),dtype=[("mask","<u8"),("bucket","u1")])
    records["mask"]=M;records["bucket"]=bucket
    rows=np.frombuffer(run([exe,"iso"],input=records.tobytes(),stdout=PIPE,check=True).stdout,"<i4").reshape(-1,11)
group=rows[:,0];h=rows[:,1];keyrow={int(x):j for j,x in enumerate(h)}
G,idx,sizes=np.unique(group,return_index=True,return_counts=True)
H=rows[idx,2:]
print("Positive-frequency affine classes",len(rows),"Q-isomorphism classes",len(G),
      "multiple positive-frequency aliases",int((sizes>1).sum()),"maximum aliases",int(sizes.max()))
print("Exact histogram of first successful cut, final bucket is untouched:",np.bincount(bucket).tolist())
live_phase=0;tested=set();mismatches=[]
for trial,S in enumerate(trials,1):
    r=keyrow[key(S)];g=int(group[r]);assert g not in tested
    n=int(rows[r,2+live_phase:].sum());f=H[:,live_phase:].sum(axis=1)
    eligible=np.array([int(x) not in tested for x in G],bool)
    above=np.flatnonzero(eligible&(f>n))
    if len(above):
        top=above[np.argmax(f[above])]
        mismatches.append((trial,S,n,len(above),[decode(x) for x in h[group==G[top]]],int(f[top])))
    tested.add(g)
    if S in passes:live_phase+=1
print("Trials outranked by an untested grouped Q-isomorphism class:",mismatches)
print("Affines for the eight successful grouped classes:",
      [[decode(x) for x in h[group==group[keyrow[key(S)]]]] for S in passes])
```
