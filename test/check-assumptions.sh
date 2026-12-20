#!/usr/bin/env bash
# rocq check writes both the context summary and diagnostics to stderr.
report=$("$@" 2>&1) || {
    status=$?
    printf '%s\n' "$report" >&2
    exit "$status"
}

# Rocq versions differ in the whitespace between sections.
printf '%s\n' "$report" | sed 's/[[:space:]]*$//; /^$/d'
