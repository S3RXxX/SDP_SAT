#!/bin/bash

output="computed_results.txt"
> "$output"

for n in $(seq 0 110); do
    file="out/sdp.$n.out"
    changed=$(tail -n 1 "$file" | awk '{print $NF}')

    printf "sdp.%d\t %s\n" "$n" "$changed" >> "$output"
done