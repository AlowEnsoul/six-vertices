// Independent finite model test. No subtree weights or centroid generation.
// Enumerate all Prüfer words. Use an adjacency matrix, breadth-first distances,
// and direct sorted sums. Compare equality with the proposed classification.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
static const int N=9;
int n,adj[N][N],d[N],distances[N][N],t[N],queue_[N],word[N],leftdeg[N];
void edge(int a,int b) { adj[a][d[a]++]=b; adj[b][d[b]++]=a; }
void decode(int num){
    fill(d,d+n,0);fill(leftdeg,leftdeg+n,1);
    for(int i=0;i<n-2;i++){word[i]=num%n;num/=n;leftdeg[word[i]]++;}
    for(int i=0;i<n-2;i++){
        int a=0;while(leftdeg[a]!=1)a++;
        edge(a,word[i]);leftdeg[a]--;leftdeg[word[i]]--;
    }
    int last=-1;
    for(int i=0;i<n;i++)if(leftdeg[i]){
        if(last<0)last=i;else edge(last,i);
    }
}
int spread(int k){int val=0;for(int i=0;i<k;i++)val+=t[n-1-i]-t[i];return val;}
bool has_tail(int need){
    for(int i=0;i<n;i++)if(d[i]==1){
        int prev=-1,v=i,len=0;
        while(d[v]==2||len==0){
            int w=adj[v][adj[v][0]==prev?1:0];prev=v;v=w;len++;
        }
        if(len>=need)return true;
    }
    return false;
}
int main(){
    cout<<"n,labeled_trees,comparisons,k1_ties,nonpath_k3_ties,failures\n";
    for(n=2;n<=N;n++){
        int words=1;for(int i=0;i<n-2;i++)words*=n;
        int ref[N]={};
        for(int i=0;i<n;i++){t[i]=0;for(int j=0;j<n;j++)t[i]+=abs(i-j);}
        sort(t,t+n);for(int k=1;k<=n/2;k++)ref[k]=spread(k);
        int count1=0,count3=0;
        for(int a=0;a<words;a++){
            decode(a);
            for(int r=0;r<n;r++){
                auto D=distances[r];fill(D,D+n,-1);D[r]=0;
                int size=1;queue_[0]=r;t[r]=0;
                for(int j=0;j<size;j++){
                    int u=queue_[j];
                    for(int h=0;h<d[u];h++){
                        int v=adj[u][h];
                        if(D[v]<0){D[v]=D[u]+1;t[r]+=D[v];queue_[size++]=v;}
                    }
                }
                if(size!=n)throw runtime_error("disconnect");
            }
            sort(t,t+n);
            bool path=*max_element(d,d+n)<=2;
            for(int k=1;k<=n/2;k++){
                int D=spread(k);
                bool tie=D==ref[k];
                bool expected=path;
                if(k==1){count1+=tie; expected=has_tail((n-1)/2);}
                if(n==6&&k==3&&!path){
                    count3+=tie;
                    expected=count(d,d+n,3)==1 && count(d,d+n,2)==2;
                }
                if(D>ref[k]||tie!=expected){
                    cerr<<"n="<<n<<" k="<<k<<" code="<<a<<" D="<<D<<"\n";
                    return 1;
                }
            }
        }
        cout<<n<<","<<words<<","<<words*(n/2)<<","<<count1<<","<<count3<<",0"<<endl;
    }
}
